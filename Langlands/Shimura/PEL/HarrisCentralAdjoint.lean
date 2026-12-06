import Langlands.Shimura.PEL.HarrisFiniteVectorsNontrivial
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Langlands.Representation.Archimedean.RelativeCohomologyCharacter

/-! # The adjoint action of the centre of the real points

A point `z` in the centre of the real points `GG(ℝ)` of the Harris similitude group commutes with
the one-parameter subgroups `t ↦ exp(t X)`; differentiating at `t = 0` shows that `z` commutes
with every `X` in the real Lie algebra, so the adjoint action of `z` on the real and on the
complexified Lie algebra is trivial:

* `center_commute_realLieAlgebra`, `realAdjoint_eq_one_of_mem_center`;
* `archimedeanPair_ad_of_mem_center`.

See `HarrisCentralAdjoint.md`.
-/

noncomputable section

open Algebra NumberField
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

include C in
/-- A point in the centre of `GG(ℝ)` commutes, in `ℝ ⊗ A`, with every element of the real Lie
algebra. -/
theorem center_commute_realLieAlgebra (z : D.rationalInvolution.Points ℝ)
    (hz : z ∈ Subgroup.center (D.rationalInvolution.Points ℝ)) (X : D.realLieAlgebra) :
    Commute ((z.1.1 : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) (X : ℝ ⊗[ℚ] A) := by
  set Mz := D.realMatrixEquiv C ((z.1.1 : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) with hMz
  set MX := D.realMatrixEquiv C (X : ℝ ⊗[ℚ] A) with hMX
  have hcomm : ∀ t : ℝ, Mz * NormedSpace.exp (t • MX) = NormedSpace.exp (t • MX) * Mz := by
    intro t
    have h := congrArg (fun g : D.rationalInvolution.Points ℝ =>
      ((g.1.1 : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A)) (Subgroup.mem_center_iff.mp hz (D.pointsExp C (t • X)))
    change D.realExp C ((t • X : D.realLieAlgebra) : ℝ ⊗[ℚ] A) * _ =
      _ * D.realExp C ((t • X : D.realLieAlgebra) : ℝ ⊗[ℚ] A) at h
    have h' := congrArg (D.realMatrixEquiv C) h
    rw [map_mul, map_mul, CentralSimpleUnitaryData.realMatrixEquiv_realExp, SetLike.val_smul,
      map_smul] at h'
    exact h'.symm
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) MX (0 : ℝ)).const_mul Mz
  have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) MX (0 : ℝ)).mul_const Mz
  have h3 : HasDerivAt (fun t : ℝ => Mz * NormedSpace.exp (t • MX))
      (NormedSpace.exp ((0 : ℝ) • MX) * MX * Mz) 0 :=
    h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hcomm t)
  have heq := h1.unique h3
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at heq
  apply (D.realMatrixEquiv C).injective
  change D.realMatrixEquiv C (_ * _) = D.realMatrixEquiv C (_ * _)
  rw [map_mul, map_mul, ← hMz, ← hMX]
  exact heq

include C in
/-- The adjoint action of a central point of `GG(ℝ)` on the real Lie algebra is trivial. -/
theorem realAdjoint_eq_one_of_mem_center (z : D.rationalInvolution.Points ℝ)
    (hz : z ∈ Subgroup.center (D.rationalInvolution.Points ℝ)) : D.realAdjoint z = 1 := by
  refine LinearMap.ext fun X => Subtype.ext ?_
  rw [AlgebraInvolution.pointsAdjoint_coe, (center_commute_realLieAlgebra D C z hz X).eq,
    mul_assoc, Units.mul_inv, mul_one]
  rfl

/-- The adjoint action of a central point of `GG(ℝ)`, as an element of `K_∞`, on the
complexified Lie algebra is trivial. -/
theorem archimedeanPair_ad_of_mem_center (k : D.archimedeanCentralizer C)
    (hk : (k : D.rationalInvolution.Points ℝ) ∈ Subgroup.center (D.rationalInvolution.Points ℝ))
    (X : D.complexLieAlgebra) : (D.archimedeanPair C).ad k X = X := by
  change D.complexAdjoint (k : D.rationalInvolution.Points ℝ) X = X
  induction X using TensorProduct.inductionOn with
  | tmul c Y =>
    rw [CentralSimpleUnitaryData.complexAdjoint_tmul, realAdjoint_eq_one_of_mem_center D C _ hk,
      Module.End.one_apply]
  | add X Y hX hY => rw [map_add, hX, hY]

section Vanishing

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Relative cohomology with coefficients in a zero module vanishes. -/
theorem _root_.Langlands.Archimedean.HarishChandraPair.cohomology_subsingleton_of_subsingleton
    {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
    [Subsingleton V] (P : HarishChandraPair K L) (ρ : Representation ℂ K V)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (q : ℕ) : Subsingleton (P.cohomology ρ π q) := by
  constructor
  intro a b
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  congr 1
  exact Subtype.ext (AlternatingMap.ext fun x => Subsingleton.elim _ _)

/-- The inclusion of the centre of `GG(ℝ)` into `K_∞`. -/
def centerToArchimedeanCentralizer :
    Subgroup.center (D.rationalInvolution.Points ℝ) →* D.archimedeanCentralizer C where
  toFun a := ⟨a.1, mem_archimedeanCentralizer_of_mem_center D C a.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type*} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- **Central characters of cohomological representations.** If the coefficient system `ξ` has
central character `χ` and the real representation `P` has central character `ω ≠ χ⁻¹`, then
`H^i(𝔤_ℂ, K_∞; P_K ⊗ ξ) = 0` in every degree. -/
theorem relativeCohomology_subsingleton_of_centralCharacter_ne
    (χ ω : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (P : RealRepresentation.{u,v,w,h} D C)
    (hω : HasCentralCharacter D.rationalInvolution P.linearAction ω) (hne : ω ≠ χ⁻¹) (i : ℕ) :
    Subsingleton (relativeCohomology D C ρ P i) := by
  set z := centerToArchimedeanCentralizer D C
  set σK := D.coefficientKRepresentation C ρ
  have hσz (a) : σK (z a) = (χ a : ℂ) • (1 : Module.End ℂ (ℂ ⊗[L] W)) :=
    LinearMap.ext fun y => (hχ a y).trans (by simp)
  have hσ : ∀ a k, σK (z a) * σK k = σK k * σK (z a) := fun a k => by
    rw [hσz, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hτ : ∀ a x, σK (z a) * D.coefficientLie ρ x = D.coefficientLie ρ x * σK (z a) :=
    fun a x => by rw [hσz, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have had : ∀ a x, (D.archimedeanPair C).ad (z a) x = x := fun a x =>
    archimedeanPair_ad_of_mem_center D C (z a) a.2 x
  have hρ : ∀ a v, P.compactAction (z a) v = (↑(((ω⁻¹) a)⁻¹) : ℂ) • v := fun a v => by
    apply Subtype.ext
    rw [MonoidHom.inv_apply, inv_inv]
    exact hω a v
  have hsurj := HarishChandraPair.tensorCohomologyCharacterMap_surjective (D.archimedeanPair C)
    (π := P.lie) σK (D.coefficientLie ρ) z ω⁻¹ hσ hτ had hρ i
  obtain ⟨a, ha⟩ : ∃ a, (χ a : ℂ) ≠ ((ω⁻¹) a : ℂ) := by
    by_contra hall
    push Not at hall
    apply hne
    rw [show χ = ω⁻¹ from MonoidHom.ext fun b => Units.ext (hall b)]
    ext b
    simp
  have hE : Subsingleton (characterVectors (σK.comp z) ω⁻¹) := by
    constructor
    intro e e'
    have h0 : ∀ e : characterVectors (σK.comp z) ω⁻¹, e = 0 := fun e => by
      apply Subtype.ext
      have h1 := e.2 a
      rw [MonoidHom.comp_apply, hσz, LinearMap.smul_apply, Module.End.one_apply] at h1
      have h2 : ((χ a : ℂ) - ((ω⁻¹) a : ℂ)) • (e : ℂ ⊗[L] W) = 0 := by
        rw [sub_smul, h1, sub_self]
      exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ha)
    rw [h0 e, h0 e']
  have hT : Subsingleton (P.finitePart.toSubmodule ⊗[ℂ] characterVectors (σK.comp z) ω⁻¹) := by
    constructor
    intro x y
    have h0 : ∀ t : P.finitePart.toSubmodule ⊗[ℂ] characterVectors (σK.comp z) ω⁻¹, t = 0 :=
      fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul v e => rw [Subsingleton.elim e 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
    rw [h0 x, h0 y]
  have hsrc := HarishChandraPair.cohomology_subsingleton_of_subsingleton (D.archimedeanPair C)
    (P.compactAction.tprod (characterVectorsGroupAction (σK.comp z) ω⁻¹ σK hσ))
    (lieTensorRepresentation P.lie (characterVectorsLieAction (σK.comp z) ω⁻¹ _ hτ)) i
  exact hsurj.subsingleton

end Vanishing

end Langlands.Shimura.KottwitzReal
