import Langlands.Endoscopy.GlobalPacket.Exhaustion.JointComparison
import Langlands.Stabilization.StandardModel.FibreComparison

/-! # The proper spectral contribution at a non-elliptic parameter -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe a b e u v p r g d w m n
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  (D : HeckeDiscrete X) {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
  {A : Type a} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A] {κ : Type b} (H : HeckeLevi X A κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  {E : Type e} (B : HeckeSystem X E) (Y : B.Classes)
  {S : Finset (FinitePlace F)} (h : X.V ⊆ S)

open Langlands.Stabilization.StandardModel Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open FibreComparison

namespace OccurrenceModel
open Selected
variable {σ : HeckeData.Symmetries F X.G} (O : OccurrenceModel.{v,p,r,g,d,w} X σ)
  {V : Type u} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
  (test : V →ₗ[ℂ] X.Level S) (z : ∀ p, (O.P (.inr p)).Occ → ℂ)
  (trace : V →L[ℂ] (O.InfiniteTuple → ℂ)) (W : Set V)

variable {W₀ : Type m} [Group W₀] {P : Type n} [Group P] {L₀ : MatrixLGroup W₀}
  {ψ : ParameterImage L₀ P} {p₀ : FinitePlace F} (R : ComponentForms ψ X.D σ p₀)
  (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{m,n,0})
  (hσ : SigmaStatement) (T : Fibres R) (k : ℝ)

/-- Proportionality of the two factors with reciprocal constants. -/
def BalancedFactors : Prop :=
  ∀ x : ψ.Components, ∃ a b : ℂ, a * b = 1 ∧ R.opHere x = a • R.endoHere (ψ.s * x) ∧
    R.opAway x = b • R.endoAway (ψ.s * x)

/-- The regular Weyl sum and the full stable expansion at matching tests.
No expected ambient discrete trace has been inserted in the first sum. -/
def ProperExpansions (l : X.Level S) (y : B.Tests) : Prop :=
  ∃ f : X.D.symmetric σ, f.val = l.val ∧
    proper D q t c H h l = (k : ℂ) *
      ∑ x : (R.terms hs ha).S, (((R.terms hs ha).sign x : ℤ) : ℂ) *
        spectral (T.weyl x) (fun w => T.op x w f) ∧
    weighted q c B Y S y = (k : ℂ) *
      ∑ x : (R.terms hs ha).S, (((R.terms hs ha).sign x : ℤ) : ℂ) *
        endoscopic hσ.constants R.barred.group (T.reps x) (fun s => T.endo x s f)

variable {D q t c H B Y h O test z trace W R hs ha hσ T k}

omit [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] in
/-- The product theorem lets one cancel the scalars before evaluating on
an arbitrary symmetric test. -/
theorem BalancedFactors.eq (hb : BalancedFactors R) (hs : FinitePlaceProductStatement)
    (x : ψ.Components) : R.op hs x = R.endo hs (ψ.s * x) := by
  obtain ⟨a,b,hab,he,hf⟩ := hb x
  let ex := (hs X.D σ p₀ R.split).2
  apply (ex (R.endoHere (ψ.s * x)) (R.endoAway (ψ.s * x))).unique _
    (ex _ _).exists.choose_spec
  intro f g
  have hv : R.op hs x (X.D.prodAt σ (.inr p₀) R.split f g) = R.opHere x f * R.opAway x g :=
    (ex (R.opHere x) (R.opAway x)).exists.choose_spec f g
  rw [hv,he,hf,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_mul_mul_comm,hab,one_mul]

/-- Apply the component comparison on the actual barred group, for the
Weyl and elliptic enumerations used in the two expansions. -/
theorem ProperExpansions.cancel (single : Single) (hd : Descends R hs T)
    (hb : BalancedFactors R) {l : X.Level S} {y : B.Tests}
    (he : ProperExpansions D q t c H B Y h R hs ha hσ T k l y) :
    weighted q c B Y S y = proper D q t c H h l := by
  obtain ⟨f,_,hw,hr⟩ := he
  rw [hr,hw]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  change ψ.Components at x
  let z := ψ.barredEquiv R.barred x
  have hwgt := hσ.constants_spec.2.2.1 R.barred.group R.barred.reductive (Quotient.out z).val
    (Quotient.out z).property (T.weyl x) (T.reps x) (T.elliptic x)
  have hrow := single hσ.constants (T.weyl x) (T.reps x) (fun w => T.op x w f)
    (fun s => T.endo x s f) (R.op hs x f) (R.endo hs (ψ.s * x) f)
    (fun w hw' => hd.1 x w hw' f) (fun s hs' => hd.2 x s hs' f)
  rw [hrow.1,hrow.2.1]
  apply congrArg (_ * ·)
  exact congrArg₂ (· * ·) (congrArg (fun r : ℝ => (r : ℂ)) hwgt.symm)
    (DFunLike.congr_fun (hb.eq hs x).symm f)

/-- With no ambient copies the packet projection vanishes. The proper
contribution can be nonzero and is retained on the right hand side. -/
theorem WeightedProducts.of_proper [IsEmpty O.C] (single : Single) (hd : Descends R hs T)
    (hb : BalancedFactors R)
    (hW : ∀ b ∈ W, ∃ (y : B.Tests) (L : ∀ v : Place F, (O.P v).Occ → ℂ),
      B.Matching S (test b) y ∧
      (∀ i, trace b i = ∏ v : NumberField.InfinitePlace F, L (.inl v) (i v)) ∧
      (∀ p ∈ S, z p = L (.inr p)) ∧ ProperExpansions D q t c H B Y h R hs ha hσ T k (test b) y) :
    O.WeightedProducts D q t c H B Y h test z trace W := by
  intro b hw
  obtain ⟨y,L,hm,ht,hz,he⟩ := hW b hw
  refine ⟨y,L,hm,ht,hz,?_⟩
  rw [he.cancel single hd hb,projectedTrace,Fintype.card_eq_zero,Nat.cast_zero,zero_mul,zero_add]

end OccurrenceModel
end Langlands.Endoscopy.GlobalPacket.Exhaustion
