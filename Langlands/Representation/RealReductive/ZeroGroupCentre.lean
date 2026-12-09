import Langlands.Representation.RealReductive.CartanPolar
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra

/-!
# The centre of `⁰G` is compact

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` of inner type, this module
proves that the centre of `⁰G = R.zeroGroup` lies in the maximal compact subgroup
`K = R.maximalCompact` and is therefore compact (`isCompact_center_zeroGroup`).

* `mem_center_of_mem_center_zeroGroup`: an element of the centre of `⁰G` is central in `G`,
  because `G = ⁰G · A_G` with `A_G` central (`zeroProjection_mul_splitProjection`,
  `splitComponent_commute`).
* `mem_maximalCompact_of_mem_center`: a central element `g ∈ G` that lies in `⁰G` lies in `K`.
  With `h = θ(g)⁻¹ g`, whose image in `𝔸` is `g† g`, the element `Z = log (g† g)` of `𝔤`
  (`logGram`) satisfies `Z† = Z` and `exp Z = h`. Since `h` is central in `G`, its image in
  `𝔸` commutes with every `Y ∈ 𝔤` (derivative of `t ↦ h exp(tY) = exp(tY) h` at `0`), and
  then so does `Z`, its self-adjoint logarithm (`commute_of_commute_exp`). Hence `Z` lies in
  the split component `𝔞_G`. As `h ∈ ⁰G`, the equality `𝔞_G ∩ ⁰𝔤 = 0` for groups of inner type
  (`eq_zero_of_mem_lieSplitComponent_of_exp_mem`) gives `Z = 0`, so `g† g = 1` and `g ∈ K`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "ρ" => AlgebraInvolution.regularMatrix R.dagger_isPositive

/-- `⁰G` is stable under the Cartan involution `θ`: every continuous real character composed
with `θ` is again one. -/
theorem cartan_mem_zeroGroup {g : G} (hg : g ∈ R.zeroGroup) : R.cartan g ∈ R.zeroGroup :=
  fun χ hχ => hg (χ.comp R.cartan.toMonoidHom) (hχ.comp R.continuous_cartan)

/-- The Cartan involution maps central elements to central elements. -/
theorem cartan_mem_center {g : G} (hg : g ∈ Subgroup.center G) :
    R.cartan g ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff] at hg ⊢
  intro x
  have h := congrArg R.cartan (hg (R.cartan x))
  rwa [map_mul, map_mul, cartan_cartan] at h

/-- The image of `θ(g)⁻¹ g` in `𝔸` is `g† g`. -/
theorem coe_toUnits_cartan_inv_mul (g : G) :
    ((R.toUnits ((R.cartan g)⁻¹ * g) : 𝔸ˣ) : 𝔸) =
      R.dagger (R.toUnits g : 𝔸) * (R.toUnits g : 𝔸) := by
  rw [map_mul, map_inv, toUnits_cartan, cartanUnits_apply, inv_inv, Units.val_mul,
    AlgebraInvolution.units_val]

/-- The image in `𝔸` of a central element of `G` commutes with every element of `𝔤`: the two
sides of `g exp(tY) = exp(tY) g` have the derivatives `g Y` and `Y g` at `t = 0`. -/
theorem commute_toUnits_of_mem_center {g : G} (hg : g ∈ Subgroup.center G)
    (Y : R.lieAlgebra) : Commute (R.toUnits g : 𝔸) (Y : 𝔸) := by
  set u : 𝔸 := (R.toUnits g : 𝔸)
  have hfun : (fun t : ℝ => u * NormedSpace.exp (t • (Y : 𝔸))) =
      fun t : ℝ => NormedSpace.exp (t • (Y : 𝔸)) * u := by
    funext t
    have hc := Subgroup.mem_center_iff.mp hg (R.exp (t • Y))
    have hc' := congrArg (fun x : G => ((R.toUnits x : 𝔸ˣ) : 𝔸)) hc
    simp only [map_mul, Units.val_mul, coe_toUnits_exp, SetLike.val_smul] at hc'
    exact hc'.symm
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Y : 𝔸) (0 : ℝ)).const_mul u
  have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Y : 𝔸) (0 : ℝ)).mul_const u
  rw [← hfun] at h2
  have h := h1.unique h2
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact h

/-- If `Z† = Z` and `exp Z` commutes with `Y` in `𝔸`, then `Z` commutes with `Y`: in the faithful
regular representation `ρ`, `ρ Z` is self-adjoint, so it is the logarithm of
`exp (ρ Z) = ρ (exp Z)` given by the continuous functional calculus, and a function of a
self-adjoint matrix commutes with everything that commutes with the matrix. -/
theorem commute_of_commute_exp {Z Y : 𝔸} (hZ : R.dagger Z = Z)
    (h : Commute (NormedSpace.exp Z) Y) : Commute Z Y := by
  have hs : IsSelfAdjoint (ρ Z) := by
    change star (ρ Z) = ρ Z
    rw [← AlgebraInvolution.regularMatrix_apply_involution, hZ]
  have hρexp : ρ (NormedSpace.exp Z) = NormedSpace.exp (ρ Z) := by
    let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    exact NormedSpace.map_exp ρ (ρ).toLinearMap.continuous_of_finiteDimensional Z
  have h1 : Commute (ρ (NormedSpace.exp Z)) (ρ Y) := h.map ρ
  rw [hρexp] at h1
  have h2 : Commute (CFC.log (NormedSpace.exp (ρ Z))) (ρ Y) := h1.cfc_real Real.log
  rw [CFC.log_exp _ hs] at h2
  show Z * Y = Y * Z
  apply AlgebraInvolution.regularMatrix_injective R.dagger_isPositive
  rw [map_mul, map_mul]
  exact h2.eq

variable (hR : R.IsInnerType)

include hR in
/-- An element of the centre of `⁰G` is central in `G`, since `G = ⁰G · A_G` with `A_G`
central. -/
theorem mem_center_of_mem_center_zeroGroup {z : R.zeroGroup}
    (hz : z ∈ Subgroup.center R.zeroGroup) : (z : G) ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hm := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz (R.zeroProjection hR g))
  simp only [Subgroup.coe_mul] at hm
  rw [← R.zeroProjection_mul_splitProjection hR g, mul_assoc,
    R.splitComponent_commute hR (R.splitProjection hR g) (z : G), ← mul_assoc, hm, mul_assoc]

include hR in
/-- **A central element of `G` lying in `⁰G` lies in `K`**, for groups of inner type. -/
theorem mem_maximalCompact_of_mem_center {g : G} (hg : g ∈ Subgroup.center G)
    (h0 : g ∈ R.zeroGroup) : g ∈ R.maximalCompact := by
  have hcen : (R.cartan g)⁻¹ * g ∈ Subgroup.center G :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (R.cartan_mem_center hg)) hg
  have hzero : (R.cartan g)⁻¹ * g ∈ R.zeroGroup :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (R.cartan_mem_zeroGroup h0)) h0
  let Z : R.lieAlgebra := ⟨R.logGram g, R.logGram_mem_lieAlgebra g⟩
  have hexpZ : NormedSpace.exp (Z : 𝔸) = (R.toUnits ((R.cartan g)⁻¹ * g) : 𝔸) := by
    rw [coe_toUnits_cartan_inv_mul]
    exact R.exp_logGram g
  have hcomm : ∀ Y : R.lieAlgebra, Commute (Z : 𝔸) (Y : 𝔸) := by
    intro Y
    have hc : Commute (NormedSpace.exp (Z : 𝔸)) (Y : 𝔸) := by
      rw [hexpZ]
      exact R.commute_toUnits_of_mem_center hcen Y
    exact R.commute_of_commute_exp (R.dagger_logGram g) hc
  have hZs : Z ∈ R.lieSplitComponent :=
    R.mem_lieSplitComponent_iff_commute.mpr ⟨R.dagger_logGram g, hcomm⟩
  have hexp : R.exp Z = (R.cartan g)⁻¹ * g := by
    apply R.toUnits_injective
    apply Units.ext
    rw [coe_toUnits_exp]
    exact hexpZ
  have hZ0 : Z = 0 := R.eq_zero_of_mem_lieSplitComponent_of_exp_mem hR hZs (hexp ▸ hzero)
  rw [mem_maximalCompact_iff_dagger_mul_self, ← coe_toUnits_cartan_inv_mul, ← hexpZ, hZ0]
  simp

include hR in
/-- The centre of `⁰G` lies in `K`. -/
theorem mem_maximalCompact_of_mem_center_zeroGroup {z : R.zeroGroup}
    (hz : z ∈ Subgroup.center R.zeroGroup) : (z : G) ∈ R.maximalCompact :=
  R.mem_maximalCompact_of_mem_center hR (R.mem_center_of_mem_center_zeroGroup hR hz) z.property

include hR in
/-- **The centre of `⁰G` is compact**, for groups of inner type: it is a closed subset of the
compact set `K ⊆ ⁰G`. -/
theorem isCompact_center_zeroGroup :
    IsCompact (Subgroup.center R.zeroGroup : Set R.zeroGroup) := by
  have : T2Space G := R.t2Space
  have hK : IsCompact ((Subtype.val : R.zeroGroup → G) ⁻¹' (R.maximalCompact : Set G)) :=
    R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage
      R.isCompact_maximalCompact
  have hC : IsClosed (Subgroup.center R.zeroGroup : Set R.zeroGroup) := by
    have hset : (Subgroup.center R.zeroGroup : Set R.zeroGroup) =
        ⋂ x : R.zeroGroup, {z | x * z = z * x} := by
      ext z
      simp only [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    exact isClosed_iInter fun x =>
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  exact hK.of_isClosed_subset hC fun z hz => R.mem_maximalCompact_of_mem_center_zeroGroup hR hz

/-- **The inclusion `⁰(⁰G) → ⁰G` as an isomorphism of topological groups**: the
homeomorphism `zeroGroupHomeomorph` is multiplicative. -/
def zeroGroupContinuousMulEquiv : (R.zeroReductive hR).zeroGroup ≃ₜ* R.zeroGroup :=
  { R.zeroGroupHomeomorph hR with map_mul' := fun _ _ => rfl }

@[simp] theorem coe_zeroGroupContinuousMulEquiv :
    ⇑(R.zeroGroupContinuousMulEquiv hR) = Subtype.val :=
  rfl

end Langlands.RealReductive.RealReductiveGroup
