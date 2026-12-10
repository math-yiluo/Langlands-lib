import Langlands.Representation.RealReductive.AdjointCentre
import Langlands.Representation.RealReductive.CartanDerivedLie
import Langlands.Representation.RealReductive.CartanRootAction
import Langlands.Representation.RealReductive.EllipticCartanPhase
import Langlands.Representation.RealReductive.EllipticCartanRoots
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Central factors in an elliptic Cartan -/

noncomputable section

set_option autoImplicit false

open LieAlgebra LieAlgebra.IsKilling LieModule
open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

local notation "𝔇" => ℂ ⊗[ℝ] LieAlgebra.derivedSeries ℝ R.lieAlgebra 1
local notation "H" => R.derivedCartan 𝔥

private theorem isCartanRoot_derivedRootOnCartan (hh : R.IsCartanSubalgebra 𝔥)
    {α : Module.Dual ℂ (H).complexification} (hα : α ≠ 0) {x : 𝔇} (hx₀ : x ≠ 0)
    (hx : ∀ y : (H).complexification, ⁅(y : 𝔇), x⁆ = α y • x) :
    R.IsCartanRoot 𝔥 (R.derivedRootOnCartan hh α) := by
  refine ⟨?_, ?_⟩
  · intro hzero
    apply hα
    have hv (u : H) : α ((H).complexificationOfReal u) = 0 := by
      obtain ⟨y, hy⟩ := R.exists_cartanZero_project_eq hh u
      have h := DFunLike.congr_fun hzero (⟨y.1, y.2.1⟩ : 𝔥)
      change α ((H).complexificationOfReal (R.cartanDerivedProjection hh ⟨y.1, y.2.1⟩)) = 0 at h
      rwa [hy] at h
    ext z
    obtain ⟨u, v, rfl⟩ := (H).exists_add_I_smul_of_mem_complexification z
    simp only [map_add, map_smul, hv, smul_zero, add_zero, LinearMap.zero_apply]
  · intro hbot
    have hm := R.complexDerivedLieInclusion_mem_cartanRootSpace hh hx
    rw [hbot, Submodule.mem_bot] at hm
    exact hx₀ (R.complexDerivedLieInclusion_injective (hm.trans (map_zero _).symm))

set_option maxHeartbeats 600000 in
/-- An elliptic Cartan element and some Cartan exponential have the same adjoint action. -/
theorem exists_cartanExponential_adjoint_eq_of_isEllipticCartan (hR : R.IsInnerType)
    (hh : R.IsEllipticCartan 𝔥) (b : R.cartanSubgroup 𝔥) :
    ∃ X : Multiplicative ↥(𝔥.toSubmodule ⊓ R.lieZeroGroup),
      R.adjoint ((cartanExponential hh.1 X : R.zeroGroup) : G) = R.adjoint ((b : R.zeroGroup) : G) := by
  let Hc := (H).complexification
  let : IsKilling ℂ 𝔇 := R.isKilling_complexDerivedLieAlgebra
  let : Hc.IsCartanSubalgebra := R.isCartanSubalgebra_complexifiedDerivedCartan hh.1
  obtain ⟨base⟩ := (rootSystem Hc).nonempty_base
  let simpleRoot : base.support → Module.Dual ℂ Hc := (rootSystem Hc).root ∘ Subtype.val
  let α (i : base.support) := R.derivedRootOnCartan hh.1.1 (simpleRoot i)
  have hroot (i : base.support) : ((i : Hc.root) : Weight ℂ Hc 𝔇).IsNonZero :=
    Hc.isNonZero_coe_root i
  choose h e f hsl he hf using fun i => exists_isSl2Triple_of_weight_isNonZero (hroot i)
  have hcoroot (i : base.support) : h i = ((rootSystem Hc).coroot i : 𝔇) :=
    (hsl i).h_eq_coroot (hroot i) (he i) (hf i)
  have hspan : LieSubalgebra.lieSpan ℂ 𝔇 (Set.range e ∪ Set.range f) = ⊤ :=
    lieSpan_range_union_eq_top_of_mem_rootSpace base e f (fun i => hcoroot i ▸ hsl i) he hf
  have hsimpleRoot (i : base.support) : simpleRoot i ≠ 0 := Weight.coe_toLinear_ne_zero_iff.mpr (hroot i)
  have he' (i : base.support) (y : Hc) : ⁅(y : 𝔇), e i⁆ = simpleRoot i y • e i :=
    lie_eq_smul_of_mem_rootSpace (he i) y
  have hf' (i : base.support) (y : Hc) : ⁅(y : 𝔇), f i⁆ = (-simpleRoot i) y • f i :=
    lie_eq_smul_of_mem_rootSpace (hf i) y
  have hα (i : base.support) : R.IsCartanRoot 𝔥 (α i) :=
    isCartanRoot_derivedRootOnCartan hh.1.1 (hsimpleRoot i) (hsl i).e_ne_zero (he' i)
  have hαneg (i : base.support) : R.IsCartanRoot 𝔥 (-α i) :=
    isCartanRoot_derivedRootOnCartan hh.1.1 (neg_ne_zero.mpr (hsimpleRoot i)) (hsl i).f_ne_zero (hf' i)
  have hre (i : base.support) (u : H) : (simpleRoot i ((H).complexificationOfReal u)).re = 0 := by
    obtain ⟨y, hy⟩ := R.exists_cartanZero_project_eq hh.1.1 u
    have him := (isImaginaryCartanRoot_of_isEllipticCartan hh (hα i)).2 (⟨y.1, y.2.1⟩ : 𝔥)
    change (simpleRoot i ((H).complexificationOfReal (R.cartanDerivedProjection hh.1.1 ⟨y.1, y.2.1⟩))).re = 0 at him
    rwa [hy] at him
  let a (i : base.support) : ℝ := Complex.arg (R.cartanRootCharacter 𝔥 (α i) b : ℂ)
  let F : Module.Dual ℂ (Module.Dual ℂ Hc) :=
    base.toWeightBasis.constr ℂ fun i => (a i : ℂ) * Complex.I
  let Z : Hc := (Module.evalEquiv ℂ Hc).symm F
  have hZ (i : base.support) : simpleRoot i Z = (a i : ℂ) * Complex.I := by
    rw [show simpleRoot i = base.toWeightBasis i from (base.toWeightBasis_apply i).symm]
    exact (Module.apply_evalEquiv_symm_apply ℂ Hc _ F).trans (base.toWeightBasis.constr_basis ℂ _ i)
  obtain ⟨U, V, hUV⟩ := (H).exists_add_I_smul_of_mem_complexification Z
  have hU (i : base.support) : simpleRoot i ((H).complexificationOfReal U) = (a i : ℂ) * Complex.I := by
    have him := congrArg Complex.im (hZ i)
    rw [hUV, map_add, map_smul, smul_eq_mul] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, hre i V, zero_mul, mul_zero, mul_one, add_zero] at him
    apply Complex.ext
    · simp [Complex.mul_re, hre i U]
    · simpa [Complex.mul_im] using him
  obtain ⟨x, hx⟩ := R.exists_cartanZero_project_eq hh.1.1 U
  let X := Multiplicative.ofAdd x
  let c := cartanExponential hh.1 X
  have hphase (i : base.support) : R.cartanRootCharacter 𝔥 (α i) c = R.cartanRootCharacter 𝔥 (α i) b := by
    apply Units.ext
    rw [cartanRootCharacter_eq_exp_of_coe_eq_exp hh.1 (hα i) (⟨x.1, x.2.1⟩ : 𝔥) c
      (coe_cartanExponential hh.1 X)]
    change Complex.exp (simpleRoot i ((H).complexificationOfReal (R.cartanDerivedProjection hh.1.1 ⟨x.1, x.2.1⟩))) = _
    rw [hx, hU]
    simpa only [norm_cartanRootCharacter_eq_one_of_isEllipticCartan hR hh, Complex.ofReal_one, one_mul]
      using Complex.norm_mul_exp_arg_mul_I (R.cartanRootCharacter 𝔥 (α i) b : ℂ)
  have hphaseNeg (i : base.support) :
      R.cartanRootCharacter 𝔥 (-α i) c = R.cartanRootCharacter 𝔥 (-α i) b := by
    simp only [R.cartanRootCharacter_neg (daggerLie_mem_of_isThetaStableCartan hh.1), hphase]
  let act (g : R.cartanSubgroup 𝔥) : 𝔇 →ₗ⁅ℂ⁆ R.complexLieAlgebra :=
    (R.complexAdjoint ((g : R.zeroGroup) : G)).toLieHom.comp R.complexDerivedLieInclusion
  have hactOnRoot {β : Module.Dual ℂ Hc} {z : 𝔇}
      (hz : ∀ y : Hc, ⁅(y : 𝔇), z⁆ = β y • z)
      (hβ : R.IsCartanRoot 𝔥 (R.derivedRootOnCartan hh.1.1 β))
      (hχ : R.cartanRootCharacter 𝔥 (R.derivedRootOnCartan hh.1.1 β) c =
        R.cartanRootCharacter 𝔥 (R.derivedRootOnCartan hh.1.1 β) b) : act c z = act b z := by
    have hm := R.complexDerivedLieInclusion_mem_cartanRootSpace hh.1.1 hz
    change R.complexAdjoint ((c : R.zeroGroup) : G) (R.complexDerivedLieInclusion z) =
      R.complexAdjoint ((b : R.zeroGroup) : G) (R.complexDerivedLieInclusion z)
    rw [complexAdjoint_eq_cartanRootCharacter_smul hh.1 hβ c hm,
      complexAdjoint_eq_cartanRootCharacter_smul hh.1 hβ b hm, hχ]
  have hact (z : 𝔇) : act c z = act b z := by
    have hz : z ∈ LieSubalgebra.lieSpan ℂ 𝔇 (Set.range e ∪ Set.range f) := hspan ▸ trivial
    induction hz using LieSubalgebra.lieSpan_induction with
    | mem z hz =>
        rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hactOnRoot (β := simpleRoot i) (he' i) (hα i) (hphase i)
        · exact hactOnRoot (β := -simpleRoot i) (hf' i) (hαneg i) (hphaseNeg i)
    | zero => rw [map_zero, map_zero]
    | add z w _ _ hz hw => rw [map_add, map_add, hz, hw]
    | smul a z _ hz => rw [map_smul, map_smul, hz]
    | lie z w _ _ hz hw => rw [LieHom.map_lie, LieHom.map_lie, hz, hw]
  refine ⟨X, LinearEquiv.ext fun y => ?_⟩
  let d := R.derivedLieProjection y
  have hd := hact ((1 : ℂ) ⊗ₜ[ℝ] d)
  change R.complexAdjoint ((c : R.zeroGroup) : G) (R.complexDerivedLieInclusion ((1 : ℂ) ⊗ₜ[ℝ] d)) =
    R.complexAdjoint ((b : R.zeroGroup) : G) (R.complexDerivedLieInclusion ((1 : ℂ) ⊗ₜ[ℝ] d)) at hd
  rw [R.complexDerivedLieInclusion_tmul, R.complexAdjoint_tmul, R.complexAdjoint_tmul] at hd
  have hd' := congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hd
  have hreOne : Complex.reLm 1 = 1 := rfl
  simp only [complexLieAlgebraCoefficient_tmul, hreOne, one_smul] at hd'
  have hz : y - (d : R.lieAlgebra) ∈ 𝔥 :=
    center_le_cartan hh.1.1 (R.sub_derivedLieProjection_mem_center y)
  have hc := R.mem_cartanSubgroup.mp c.2 _ hz
  have hb := R.mem_cartanSubgroup.mp b.2 _ hz
  change R.adjoint ((c : R.zeroGroup) : G) y = R.adjoint ((b : R.zeroGroup) : G) y
  nth_rw 1 2 [← sub_add_cancel y (d : R.lieAlgebra)]
  rw [map_add, map_add, hc, hb, hd']

/-- The centre of `⁰G` pulled back to a Cartan subgroup. -/
def cartanCentralSubgroup (𝔥 : LieSubalgebra ℝ R.lieAlgebra) : Subgroup (R.cartanSubgroup 𝔥) :=
  (Subgroup.center R.zeroGroup).comap (R.cartanSubgroup 𝔥).subtype

/-- Every elliptic Cartan element is a central element times an element of the Cartan's identity component. -/
theorem exists_center_mul_of_mem_ellipticCartan (hconn : R.IsConnectedRealPoints)
    (hR : R.IsInnerType) (hh : R.IsEllipticCartan 𝔥) (b : R.cartanSubgroup 𝔥) :
    ∃ z ∈ R.cartanCentralSubgroup 𝔥,
      ∃ c ∈ Subgroup.connectedComponentOfOne (R.cartanSubgroup 𝔥), z * c = b := by
  obtain ⟨X, hX⟩ := exists_cartanExponential_adjoint_eq_of_isEllipticCartan hR hh b
  let c := cartanExponential hh.1 X
  refine ⟨b * c⁻¹, ?_, c, cartanExponential_mem_connectedComponentOfOne hh.1 X, inv_mul_cancel_right _ _⟩
  have hz : (((b * c⁻¹ : R.cartanSubgroup 𝔥) : R.zeroGroup) : G) ∈ Subgroup.center G := by
    apply (R.adjoint_eq_one_iff_mem_center_of_connectedRealPoints hconn _).mp
    change R.adjoint (((b : R.zeroGroup) : G) * (((c : R.zeroGroup) : G))⁻¹) = 1
    rw [map_mul, map_inv, hX, mul_inv_cancel]
  change ((b * c⁻¹ : R.cartanSubgroup 𝔥) : R.zeroGroup) ∈ Subgroup.center R.zeroGroup
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp hz (g : G)

end Langlands.RealReductive.RealReductiveGroup
