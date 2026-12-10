import Langlands.Representation.RealReductive.CartanSubgroupExponential
import Langlands.Representation.RealReductive.CompactCartanDominantParameter
import Langlands.Representation.RealReductive.DiscreteSeriesIdentityComponentExpansion
import Langlands.Representation.RealReductive.EllipticCartanIdentityComponentAction

/-! # Compact Cartan data for the identity-component character formula -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (hI : R.IsInnerType) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "D" => R.zeroGroup
local notation "H" => Subgroup.connectedComponentOfOne D
local notation "R₀" => R.zeroReductive hI
local notation "S" => RealReductiveGroup.identityComponent R₀
local notation "𝔱₀" => R.zeroCartanSubalgebra hI 𝔥
local notation "𝔱" => identityComponentCartan R₀ 𝔱₀
local notation "T" => compactCartanSubgroup S 𝔱
local notation "B" => R.cartanSubgroup 𝔥
local notation "Btilde₀" => rhoCoverOnIdentityComponent R 𝔥 P
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "i" => R.cartanIdentityComponentLieInclusion hI 𝔥
local notation "res" => R.cartanIdentityComponentRootRestriction hI 𝔥

/-- The projection of the restricted ρ-cover to the compact Cartan of `(⁰G)⁰`. -/
def rhoCoverCompactCartanProjection (hh : R.IsCartanSubalgebra 𝔥) : Btilde₀ →* T :=
  ((R₀).compactCartanEquivFromIdentityComponent 𝔱₀).symm.toMonoidHom.comp
    (((B).subtype.comp ((proj).comp (Btilde₀).subtype)).codRestrict
      ((R₀).compactCartanSubgroup 𝔱₀) fun x => by
        rw [R.compactCartanSubgroup_zeroCartanSubalgebra hI hh, Subgroup.mem_inf]
        exact ⟨(proj x.1).2, x.2⟩)

@[simp]
theorem coe_rhoCoverCompactCartanProjection (hh : R.IsCartanSubalgebra 𝔥) (x : Btilde₀) :
    ((rhoCoverCompactCartanProjection hI hh x : T) : H) = rhoCoverProjectionToIdentityComponent x :=
  Subtype.ext rfl

/-- The two projections to the original Cartan agree. -/
theorem cartanIdentityComponentInclusion_rhoCoverCompactCartanProjection
    (hh : R.IsCartanSubalgebra 𝔥) (x : Btilde₀) :
    R.cartanIdentityComponentInclusion hI 𝔥 hh (rhoCoverCompactCartanProjection hI hh x) = proj x.1 :=
  Subtype.ext rfl

theorem continuous_rhoCoverCompactCartanProjection (hh : R.IsCartanSubalgebra 𝔥) :
    Continuous (rhoCoverCompactCartanProjection (P := P) hI hh) := by
  apply continuous_induced_rng.2
  change Continuous fun x : Btilde₀ => (rhoCoverCompactCartanProjection hI hh x : H)
  simp_rw [coe_rhoCoverCompactCartanProjection, rhoCoverProjectionToIdentityComponent]
  exact (continuous_subtype_val.comp (continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _

/-- A regular point of the original ρ-cover projects to a regular point of the compact Cartan. -/
theorem isRegular_rhoCoverCompactCartanProjection (hconn : R.IsConnectedRealPoints)
    (hell : R.IsEllipticCartan 𝔥) (hP : R.IsCartanPositiveSystem 𝔥 P)
    (x : Btilde₀) (hx : x.1 ∈ R.rhoCoverRegularSet 𝔥 P) :
    (S).IsRegular (rhoCoverCompactCartanProjection hI hell.1.1 x : H) := by
  rw [coe_rhoCoverCompactCartanProjection, isRegular_identityComponent_iff,
    R.isRegular_zeroReductive_iff hI]
  exact R.isRegular_of_mem_rhoCoverRegularSet hconn hell.1
    hP (fun _ ha => R.finrank_cartanRootSpace_eq_one hell.1 ha) hx

/-- A norm-one Cartan exponential is an exponential in the compact Cartan of `(⁰G)⁰`. -/
theorem exists_identityComponentCartan_exp (hh : R.IsCartanSubalgebra 𝔥)
    (Y : R.cartanZeroLieAlgebra 𝔥) :
    ∃ X : 𝔱, i X = R.cartanZeroToCartan 𝔥 Y ∧
      ((S).exp (X : (S).lieAlgebra) : D) = R.cartanZeroExp 𝔥 Y := by
  let e := (R₀).cartanEquivFromIdentityComponent 𝔱₀
  obtain ⟨X₀, hX₀⟩ := exists_zeroCartanInclusion_eq hI
    (fun X => ⟨R.zeroCartanInclusion hI 𝔥 X, rfl⟩)
    (R.isCartanSubalgebra_zeroCartanSubalgebra hI hh) hh
    (R.cartanZeroToCartan_mem_lieZeroGroup Y)
  let X := e.symm X₀
  have hX : i X = R.cartanZeroToCartan 𝔥 Y := by
    change R.zeroCartanInclusion hI 𝔥 (e (e.symm X₀)) = _
    rw [e.apply_symm_apply]
    exact hX₀
  refine ⟨X, hX, Subtype.ext ?_⟩
  rw [identityComponent_exp_coe, R.coe_exp_zeroReductive hI, coe_cartanZeroExp]
  exact congrArg R.exp (congrArg Subtype.val hX)

/-- A positive system on the compact Cartan of `(⁰G)⁰` is the restriction of a positive
system on the original Cartan. -/
theorem exists_cartanPositiveSystem_identityComponent (hell : R.IsEllipticCartan 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hΔ : (S).IsPositiveSystem 𝔱 Δ) :
    ∃ Q : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 Q ∧
      Δ = res '' (Q : Set (𝔥 →ₗ[ℝ] ℂ)) := by
  classical
  have ht := (R₀).isCompactCartan_identityComponentCartan 𝔱₀
    (R.isCompactCartan_zeroCartanSubalgebra hI hell)
  obtain ⟨X, hX, rfl⟩ := hΔ
  let Q₀ := (S).compactCartanPositiveFinset ht X
  have hQ₀ := (S).isCartanPositiveSystem_compactCartanPositiveFinset ht hX
  have hQ₀set : (Q₀ : Set (𝔱 →ₗ[ℝ] ℂ)) = (S).positiveRootsOf 𝔱 X :=
    (S).coe_compactCartanPositiveFinset ht X
  let Q := (P ∪ P.image Neg.neg).filter (fun α => res α ∈ Q₀)
  have he (α : 𝔥 →ₗ[ℝ] ℂ) : α ∈ P ∪ P.image Neg.neg ↔ R.IsCartanRoot 𝔥 α := by
    rw [hP.1, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨β, hβ, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (by simpa only [neg_neg] using hβ)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨-α, h, neg_neg α⟩
  have hm (α : 𝔥 →ₗ[ℝ] ℂ) : α ∈ Q ↔ R.IsCartanRoot 𝔥 α ∧ res α ∈ Q₀ := by
    change α ∈ (P ∪ P.image Neg.neg).filter (fun α => res α ∈ Q₀) ↔ _
    rw [Finset.mem_filter, he]
  let e := R.cartanIdentityComponentRootEquiv hI 𝔥 hell.1.1
  have hr {α : 𝔥 →ₗ[ℝ] ℂ} (ha : R.IsCartanRoot 𝔥 α) : (S).IsRoot 𝔱 (res α) :=
    (e ⟨α, ha⟩).2
  have hneg {α : 𝔥 →ₗ[ℝ] ℂ} (ha : R.IsCartanRoot 𝔥 α) : R.IsCartanRoot 𝔥 (-α) := by
    rw [hP.1, neg_neg, or_comm]
    exact (hP.1 _).mp ha
  refine ⟨Q, ⟨fun α => ?_, fun α ha hn => ?_, fun α ha β hb hab => ?_⟩, ?_⟩
  · rw [hm, hm, map_neg]
    constructor
    · intro ha
      rcases (hQ₀.1 _).mp (hr ha) with hp | hn
      · exact Or.inl ⟨ha, hp⟩
      · exact Or.inr ⟨hneg ha, hn⟩
    · rintro (ha | hn)
      · exact ha.1
      · exact neg_neg α ▸ hneg hn.1
  · exact hQ₀.2.1 _ ((hm _).mp ha).2 (by simpa only [map_neg] using ((hm _).mp hn).2)
  · refine (hm _).mpr ⟨hab, ?_⟩
    rw [map_add]
    apply hQ₀.2.2 _ ((hm _).mp ha).2 _ ((hm _).mp hb).2
    change (S).IsRoot 𝔱 (res α + res β)
    rw [← map_add]
    exact hr hab
  · rw [← hQ₀set]
    ext β
    constructor
    · intro hb
      have hb₀ : β ∈ Q₀ := hb
      obtain ⟨α, ha⟩ := e.surjective ⟨β, hQ₀.isCartanRoot hb₀⟩
      have hres : res α.1 = β := congrArg Subtype.val ha
      exact ⟨α.1, (hm _).mpr ⟨α.2, hres.symm ▸ hb₀⟩, hres⟩
    · rintro ⟨α, ha, rfl⟩
      exact ((hm _).mp ha).2

/-- The half-sum of the compact positive roots is the restriction of the original half-sum. -/
theorem rho_identityComponent_eq (hh : R.IsCartanSubalgebra 𝔥)
    (hP : R.IsCartanPositiveSystem 𝔥 P) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hΔ : Δ = res '' (P : Set (𝔥 →ₗ[ℝ] ℂ))) (X : 𝔱) :
    rho Δ X = R.rhoFunctional 𝔥 P (i X) := by
  classical
  have himage : Δ = (P.image res : Set (𝔱 →ₗ[ℝ] ℂ)) := by rw [hΔ, Finset.coe_image]
  have hinj : Set.InjOn res (P : Set (𝔥 →ₗ[ℝ] ℂ)) :=
    (R.cartanIdentityComponentRootRestriction_injOn hI 𝔥 hh).mono fun _ h => hP.isCartanRoot h
  rw [himage, rho, finsum_mem_coe_finset, Finset.sum_image hinj, rhoFunctional,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sum_apply,
    Complex.real_smul, smul_eq_mul]
  simp only [cartanIdentityComponentRootRestriction_apply]
  push_cast
  ring

end Langlands.RealReductive.RealReductiveGroup
