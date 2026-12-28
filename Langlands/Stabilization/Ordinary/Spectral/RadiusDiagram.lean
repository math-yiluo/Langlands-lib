import Langlands.Stabilization.Ordinary.Spectral.RadiusIdentity
import Langlands.Stabilization.Global.HeckeConnectedProof
import Langlands.Stabilization.Global.HeckeProperProof
import Langlands.Stabilization.Global.HeckeComponentProof
import Langlands.Stabilization.Global.HeckeDictionaryProof
import Langlands.Stabilization.Global.HeckeOrdinarySumProof
import Langlands.Stabilization.Global.HeckeSizeProof

/-! # Comparing the connected elliptic sum with the adelic radius identity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 300000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral
open Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeSpectrum Langlands.Stabilization.Global.HeckeRegroup
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe r u v w z

variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
  {D : HeckeDiagram A} {i : Idx} (P : D.Principal i)

/-- Read the principal class on the current site and each proper class on its child. -/
def SourceAligned (g : P.system.Tests) (E : Evaluation.{v,w} F) :
    HeckeDiagram.AllClasses (A.site i).S → Prop
  | .inl c => HeckeDiagram.Aligned.{r,u,v,w,z} D i (g (.inl c)) E
  | .inr c => HeckeDiagram.Aligned.{r,u,v,w,z} D (A.next i c) (g (.inr c)) E

private theorem evaluate_source (hD : D.Inputs) (g : P.system.Tests) (E : Evaluation.{v,w} F)
    (e : HeckeDiagram.AllClasses (A.site i).S) (ha : SourceAligned.{r,u,v,w,z} P g E e)
    {t : ℝ} (ht : 0 ≤ t) : P.forms t e (g e) = E.atSize t := by
  have laws : HeckeRegroup.Laws.{v,w,z} :=
    ⟨heckeRegroup, heckeSize, adelicUnitSum, adelicLevelSum, adelicLevelSum,
      adelicTransferRealization, adelicDiscreteDecomposition⟩
  have he := (heckeOrdinarySum laws heckeComponent heckeProper heckeDictionary D hD).1
  cases e with
  | inl c => exact (he i _ E ha).1 t ht
  | inr c => exact (he (A.next i c) _ E ha).1 t ht

variable [LocallyOfFiniteType (D.X i).G.X.hom] [IsAffineHom (D.X i).G.X.hom]
  {T : AdelicTwist F (D.X i).G} {K : AdelicLevels F (D.X i).G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} T K ram I}
  (B : AdelicEndoscopicFamily.{v,w,v,w,z} S) (N : AdelicSpectralNorms T) (d : I → ℂ)

/-- One simultaneous display of an adelic test on the two sides. The dictionary
is needed only at the indicated radius. No equality of global weights or sizes
is imposed here. -/
structure Display (t : ℝ) (φ : T.Test) where
  V : Finset (FinitePlace F)
  good : ram ⊆ V
  unit : IsUnitOff K.L V φ.val
  g : B.Matches V
  matchTest : ∀ j, (B.source j.val).tests.IsMatch V φ (g j)
  W : Finset (FinitePlace F)
  contains : (D.X i).V ⊆ W
  f : (D.X i).Level W
  h : P.system.Tests
  ordinary : P.system.Matching W f h
  classes : ↥(B.E V) ≃ ↥(P.system.active W)
  dictionary : (D.C i).Dictionary S N d t (includeLevel f) φ
  sources : ∀ j, SourceAligned.{r,u,v,w,z} P h (sourceTest B j.val (g j)) (classes j).val

variable {P B N d} {t : ℝ} {φ : T.Test}

namespace Display
variable (X : Display P B N d t φ)

/-- Ordinary minus MW, separating the change of weight from the change of radius. -/
def discrepancy (j : ↥(B.E X.V)) : ℂ :=
  let a := value B j.val t (X.g j)
  (P.system.iota (X.classes j).val - B.weight j.val) * a +
    B.weight j.val * (a - transported (B.source j.val) N t (X.g j))

theorem compare (hD : D.Inputs) (hB : B.Inputs N) (ht : 0 ≤ t) (hi : P.Identity t) :
    trace S N t d φ - trace S N t B.coefficients φ = ∑ j, X.discrepancy j := by
  have hinv : (D.C i).invariant t (includeLevel X.f) = trace S N t d φ :=
    ((heckeDictionary heckeComponent heckeRegroup adelicUnitSum adelicLevelSum
      (D.C i) S N d (includeLevel X.f) φ).1 t X.dictionary).2
  have hsum : trace S N t d φ = ∑ j : ↥(B.E X.V),
      P.system.iota (X.classes j).val * value B j.val t (X.g j) := by
    rw [← hinv, hi.finite X.W X.contains X.f X.h X.ordinary,
      ← Finset.sum_coe_sort (P.system.active X.W)]
    symm
    refine Fintype.sum_equiv X.classes _ _ fun j => ?_
    exact congrArg (P.system.iota (X.classes j).val * ·)
      (evaluate_source P hD X.h _ _ (X.sources j) ht).symm
  have hmw : trace S N t B.coefficients φ = endoscopic B N t X.g :=
    formula hB X.good X.unit X.matchTest t
  rw [hsum, hmw]
  change _ - (∑ j : ↥(B.E X.V), B.weight j.val * transported (B.source j.val) N t (X.g j)) = _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold discrepancy
  ring

theorem agree (hD : D.Inputs) (hB : B.Inputs N) (ht : 0 ≤ t) (hi : P.Identity t)
    (weights : ∀ j, P.system.iota (X.classes j).val = B.weight j.val)
    (sizes : PreservesSize B N) : trace S N t d φ = trace S N t B.coefficients φ := by
  apply sub_eq_zero.mp
  rw [X.compare hD hB ht hi]
  refine Finset.sum_eq_zero fun j _ => ?_
  have he : transported (B.source j.val) N t (X.g j) = value B j.val t (X.g j) :=
    source_radius (fun k hk => sizes j.val _ ⟨k, hk, rfl⟩) t (X.g j)
  simp only [discrepancy, weights j, he, sub_self, zero_mul, mul_zero, zero_add]

end Display

/-- In the quasisplit case connected stabilization supplies the ordinary sum.
Only one aligned display is required for each target test. -/
theorem of_quasisplit (P : D.Principal i) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (hD : D.Inputs) (hB : B.Inputs N) (ht : 0 ≤ t) (sizes : PreservesSize B N)
    (cover : ∀ φ : T.Test, ∃ X : Display P B N d t φ,
      ∀ j, P.system.iota (X.classes j).val = B.weight j.val) : Identity B N d t := by
  have hi := (heckeConnected heckeProper D hD i P (fun hn => (hn hq).elim)).1 t ht
  apply (identity_iff hB).mpr
  funext φ
  obtain ⟨X, hw⟩ := cover φ
  exact X.agree hD hB ht hi hw sizes

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius
