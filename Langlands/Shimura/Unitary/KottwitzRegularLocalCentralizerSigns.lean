import Langlands.Shimura.Unitary.KottwitzCommutativeCentralizerSign
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # Unit signs in both local regular matching sums -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MeasureTheory NumberField
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme
open Langlands.Shimura.KottwitzDual Langlands.Shimura.KottwitzUnramified
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1300000

universe u v w uU

namespace Langlands.GroupScheme

/-- Commutativity of an affine group scheme can be checked on its affine points
by taking the two projections from the product of the scheme with itself. -/
theorem isCommMonObj_of_affinePoints_commute {R : CommRingCat.{u}}
    (G : GroupScheme (Spec R)) [IsAffine G.X.left]
    (h : ∀ (B : CommAlgCat R) (x y : G.affinePoints B), Commute x y) :
    IsCommMonObj G.X := by
  have : IsAffine (G.X ⊗ G.X).left := by
    rw [Over.tensorObj_left]
    infer_instance
  obtain ⟨B, ⟨e⟩⟩ := (essImage_algSpec (G := G.X ⊗ G.X)).mpr inferInstance
  apply (isCommMonObj_iff_isMulCommutative _).2
  intro T
  refine ⟨⟨fun x y => ?_⟩⟩
  let pre := lift x y ≫ e.inv
  have he := (h B.unop (e.hom ≫ fst G.X G.X) (e.hom ≫ snd G.X G.X)).eq
  have he' := congrArg (fun z : G.affinePoints B.unop => pre ≫ z) he
  simpa only [MonObj.comp_mul, pre, Category.assoc, Iso.inv_hom_id_assoc, lift_fst, lift_snd]
    using he'

end Langlands.GroupScheme

namespace Langlands.Shimura.KottwitzLocal

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

variable {E : Type u} {K : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
  {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

private local instance (F : PadicField.{uU} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

local notation "F" => BaseField p
local notation "G" => LocalPoints σ (rationalPrimePlace p)

/-- An ordinary centralizer model of a point with separable chart polynomials
is a commutative group scheme. -/
theorem CentralizerModel.isCommMonObj_of_separable_chart {x : G}
    (I : CentralizerModel (p := p) (AlgHom.id F F) x)
    (hx : ∀ w, (chartEquiv c.charts (x.1.1 : F ⊗[ℚ] A) w).charpoly.Separable) :
    IsCommMonObj I.group.X := by
  let : IsAffine I.group.X.left := I.affine
  apply isCommMonObj_of_affinePoints_commute
  intro R g h
  have hg := (mem_centralizerOn_id_iff R x (I.points R g).val).mp (I.points R g).property
  have hh := (mem_centralizerOn_id_iff R x (I.points R h).val).mp (I.points R h).property
  have hcomm := commute_of_commute_changeCoefficients c hx
    (hg.map (pointsUnitPart (F ⊗[F] R))) (hh.map (pointsUnitPart (F ⊗[F] R)))
  apply (I.points R).injective
  rw [map_mul, map_mul]
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (Units.ext hcomm.eq) (mul_comm _ _)

variable [Module.Finite ℚ A] {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
  {nfun : (K →+* ℂ) → ℕ} {j : ℕ} {T : TestDatum.{u, v, w, uU} c θ nfun j}

/-- The sign-removal clause of `CommutativeCentralizerSignStatement` for the
ordinary stable sum and the twisted norm sum at the test prime. -/
abbrev RegularLocalCentralizerSignsStatement (B : SphericalBaseChange hΦ T) : Prop :=
  ∀ gamma : G, IsRegularSemisimple T.geometric gamma →
    letI := T.extension.localData.topology
    letI := T.extension.localData.valuativeRel
    letI := T.extension.localData.localField
    letI := T.extensionAlgebra
    letI := T.extensionScalarTower
    let idG := MonoidHom.id G
    let X : Set G := {x | IsStablyConjugate gamma x}
    let Y : Set T.ExtensionPoints := {x | T.IsNormOf gamma x}
    ∀ (rF : ConjugacyRepresentatives idG X) (rU : ConjugacyRepresentatives T.twist Y)
      (mF : Measure G) (mU : Measure T.ExtensionPoints)
      (oF : RegularOrbitalMeasures idG mF X) (oU : RegularOrbitalMeasures T.twist mU Y)
      (Q : QuasiSplitCentralizer p)
      (IF : ∀ i, CentralizerModel (p := p) (AlgHom.id F F) (rF.rep i : G))
      (IU : ∀ i, CentralizerModel (p := p) T.extensionFrobenius (rU.rep i : T.ExtensionPoints))
      (innerF : ∀ i, Q.action.IsEtaleInnerForm (IF i).group)
      (innerU : ∀ i, Q.action.IsEtaleInnerForm (IU i).group),
    let f := complexHeckeFunction B.fj
    let phi := complexHeckeFunction T.phi
    rF.signedOrbitalIntegral oF (fun i => centralizerSign Q (IF i).group (innerF i)) f =
      rF.signedOrbitalIntegral oF (fun _ => 1) f ∧
    rU.signedOrbitalIntegral oU (fun i => centralizerSign Q (IU i).group (innerU i)) phi =
      rU.signedOrbitalIntegral oU (fun _ => 1) phi

theorem regularLocalCentralizerSigns (B : SphericalBaseChange hΦ T) :
    RegularLocalCentralizerSignsStatement B := by
  intro gamma hgamma
  dsimp only
  intro rF rU mF mU oF oU Q IF IU innerF innerU
  obtain ⟨i, _⟩ := rF.covers ⟨gamma, ⟨1, by simp⟩⟩
  let : IsCommMonObj (IF i).group.X :=
    (IF i).isCommMonObj_of_separable_chart (c := c) fun w => by
      rw [charpoly_chart_of_isStablyConjugate T.geometric (rF.rep i).property]
      exact separable_chart_of_isRegularSemisimple T.geometric hgamma w
  let : IsCommMonObj Q.group.X :=
    Q.action.isCommMonObj_of_commutative_innerForm (innerF i)
  have hF : (fun i => centralizerSign Q (IF i).group (innerF i)) = fun _ => 1 :=
    funext fun i => commutativeLocalCentralizerSign p Q (IF i).group (innerF i)
  have hU : (fun i => centralizerSign Q (IU i).group (innerU i)) = fun _ => 1 :=
    funext fun i => commutativeLocalCentralizerSign p Q (IU i).group (innerU i)
  rw [hF, hU]
  exact ⟨rfl, rfl⟩

end Langlands.Shimura.KottwitzLocal
