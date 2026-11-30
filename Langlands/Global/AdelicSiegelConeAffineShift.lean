import Langlands.Global.AdelicEisensteinUnitaryExponentReduction
import Langlands.Global.AdelicEisensteinWeakConstantTermRemainderStatement
import Langlands.Global.AdelicSiegelConeExponentBound

/-! # Cone equations from affine exponent labels

A regular-chamber polynomial orbit expansion with strictly negative normalized real
exponent patterns gives a uniform-order cone equation for its meromorphic continuation
on the imaginary axis. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)
  (J : StandardIndex F G fam.i fam.ν)
  {P M : GroupScheme (Spec (CommRingCat.of F))} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)

local notation "Param" => ComplexCharacterParameter F P
local notation "Target" => ComplexCharacterParameter F (fam.P J)
local notation "Fun" => AdelicGroupPoints F G → ℂ
local notation "A₀" => intrinsicSubgroup F T₀
local notation "Δc" => ComplementarySimpleRoot fam J
local notation "iParam" => imaginaryParameter F P
local notation "siegelPoint" => positiveMap F G fam.T fam.i T₀ j
local notation "splitPoint" => map F (fam.P J) G (fam.p J)
local notation "ρJ" => halfModulusParameter F (fam.P J)

/-- A translation equation on the regular chamber with roots given by affine labels
continues throughout the holomorphy domain, retaining all root multiplicities. -/
theorem isTranslationPolynomialSolution_of_regularAffineShifts
    {k d : ℕ} {rem : Param → Fun} {D : Set Param}
    (hrem : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => rem lam g) D)
    (L : Fin k → Param →ₗ[ℂ] Target) (c : Fin k → Target)
    (b : fam.positiveSplitComponent J) (R : ℝ)
    (hreg : ∀ lam, r.IsRegularParameter hA hT R lam →
      IsTranslationPolynomialSolution (splitPoint b.val)
        (∏ i, (X - C (parameterPower F (fam.P J) (L i lam + c i) b.val)) ^ (d + 1)) (rem lam))
    {lam : Param} (hlam : lam ∈ D) :
    IsTranslationPolynomialSolution (splitPoint b.val)
      (∏ q : Fin (k * (d + 1)), (X - C (parameterPower F (fam.P J)
        (L (finProdFinEquiv.symm q).1 lam + c (finProdFinEquiv.symm q).1) b.val))) (rem lam) := by
  let σ : Fin k × Fin (d + 1) ≃ Fin (k * (d + 1)) := finProdFinEquiv
  let root (i : Fin k) (lam' : Param) := parameterPower F (fam.P J) (L i lam' + c i) b.val
  let roots (q : Fin (k * (d + 1))) (lam' : Param) := root (σ.symm q).1 lam'
  change IsTranslationPolynomialSolution (splitPoint b.val) (∏ q, (X - C (roots q lam))) (rem lam)
  have hroots (q : Fin (k * (d + 1))) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] Param) :
      Differentiable ℂ (roots q ∘ e) := by
    simpa only [Function.comp_def, roots, root, LinearMap.comp_apply, LinearEquiv.coe_coe] using
      differentiable_parameterPower_affine ((L (σ.symm q).1).comp e.toLinearMap) (c (σ.symm q).1) b.val
  apply UnitaryExponent.isTranslationPolynomialSolution_of_regular r hA hT fam.connectedReductive
    rem hrem roots hroots (splitPoint b.val) R _ hlam
  intro lam' hlam'
  rw [← σ.prod_comp, Fintype.prod_prod_type]
  simp only [roots, Equiv.symm_apply_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact hreg lam' hlam'

/-- Regular-chamber equations with affine labels and finite strict normalized real patterns
on the cone yields a uniform order and decay rate for the continued family's shift equations. -/
def SiegelConeAffineShiftStatement [Fintype Δc] : Prop :=
  IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j →
  ∀ (δ : ℝ), 0 < δ →
  ∀ (rem : Param → Fun) (D : Set Param), Set.range iParam ⊆ D →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => rem lam g) D) →
  ∀ (k d : ℕ) (L : Fin k → Param →ₗ[ℂ] Target) (c : Fin k → Target)
    (coeff : Fin k → Δc → ℝ),
    (∀ i, (∀ α, coeff i α ≤ 0) ∧ ∃ α, coeff i α < 0) →
    (∀ i x (s : A₀) (b : fam.positiveSplitComponent J), splitPoint b.val = siegelPoint s →
      realParameterPairing F (fam.P J)
        (parameterRealPart F (fam.P J) (L i (iParam x) + c i)) (characterLog F (fam.P J) b.val) =
        ∑ α : Δc, coeff i α * logNormHom F T₀ s.val (j ≫ α.val.val)) →
    (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam →
      ∀ b : fam.positiveSplitComponent J,
        IsTranslationPolynomialSolution (splitPoint b.val)
          (∏ i, (X - C (parameterPower F (fam.P J) (L i lam + c i + ρJ) b.val)) ^ (d + 1))
          (rem lam)) →
    ∃ ε > 0, ∀ x, HasConeShiftEquations F G fam.T fam.i fam.ν T₀ j J.val δ ε (k * (d + 1))
      (rem (iParam x))

set_option maxHeartbeats 1200000 in
/-- The root polynomial of the regular equation continues across collisions of roots on
the imaginary axis, where the normalized real patterns give its cone bounds. -/
theorem siegelConeAffineShift [Fintype Δc] : fam.SiegelConeAffineShiftStatement j J r hA hT := by
  classical
  intro hsetup δ hδ rem D hD hrem k d L c coeff hneg hreal hshift
  let S : Finset (Δc → ℝ) := Finset.univ.image coeff
  have hmem (i : Fin k) : coeff i ∈ S := Finset.mem_image_of_mem coeff (Finset.mem_univ i)
  have hnegS : ∀ v ∈ S, (∀ α, v α ≤ 0) ∧ ∃ α, v α < 0 := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact hneg i
  obtain ⟨ε, hε, hcone⟩ := fam.siegelConeExponentBound j J hsetup S δ hδ hnegS
  obtain ⟨R, hR⟩ := hshift
  refine ⟨ε, hε, fun x s hJ hx hcmp => ?_⟩
  obtain ⟨b, hb, hbound⟩ := hcone s hJ
    (fun α => hx α.val.val α.val.property α.property)
    (fun α β => hcmp α.val.val α.val.property α.property β.val.val β.val.property β.property)
  let idx (q : Fin (k * (d + 1))) : Fin k := (finProdFinEquiv.symm q).1
  let c' (i : Fin k) := c i + ρJ
  refine ⟨fun q => parameterPower F (fam.P J) (L (idx q) (iParam x) + c' (idx q)) b.val,
    ?_, ?_⟩
  · intro q β hβ hβJ
    dsimp only [c']
    rw [← add_assoc]
    exact hbound (L (idx q) (iParam x) + c (idx q)) (coeff (idx q)) (hmem (idx q))
      (hreal (idx q) x s b hb) ⟨⟨β, hβ⟩, hβJ⟩
  · rw [← hb]
    refine fam.isTranslationPolynomialSolution_of_regularAffineShifts J r hA hT hrem L c' b R
      (fun lam hlam => ?_) (hD ⟨x, rfl⟩)
    simpa only [c', add_assoc] using hR lam hlam b

end Langlands.Global.StandardParabolicFamily
