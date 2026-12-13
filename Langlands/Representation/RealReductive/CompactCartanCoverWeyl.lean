import Langlands.Representation.RealReductive.BlattnerModelCoverKernel

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.IsCompactCartanCover
open RealReductiveGroup
open private RealReductiveGroup.exists_exp_eq_of_mem_compactCartan from
  Langlands.Representation.RealReductive.ConnectedCompactCartan
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type v} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {S : RealReductiveGroup B H}

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {𝔰 : LieSubalgebra ℝ S.lieAlgebra}
  {p : H →* G} {e : 𝔰 ≃ₗ[ℝ] 𝔱} (hp : IsCompactCartanCover R S 𝔱 𝔰 p e)

local notation "I₁" => Subgroup.connectedComponentOfOne G
local notation "I₂" => Subgroup.connectedComponentOfOne H
local notation "T₁" => R.compactCartanSubgroup 𝔱
local notation "T₂" => S.compactCartanSubgroup 𝔰
local notation "N₁" => weylNormalizer I₁ T₁
local notation "N₂" => weylNormalizer I₂ T₂
local notation "Z₁" => MonoidHom.ker (weylConjugation I₁ T₁)
local notation "Z₂" => MonoidHom.ker (weylConjugation I₂ T₂)
local notation "F" => formEquiv e

include hp

theorem det_adjoint_restrict (g : H)
    (hg : ∀ X ∈ 𝔰.toSubmodule, S.adjoint g X ∈ 𝔰.toSubmodule)
    (hg' : ∀ X ∈ 𝔱.toSubmodule, R.adjoint (p g) X ∈ 𝔱.toSubmodule) :
    LinearMap.det ((R.adjoint (p g)).toLinearMap.restrict hg') =
      LinearMap.det ((S.adjoint g).toLinearMap.restrict hg) := by
  have hconj : (R.adjoint (p g)).toLinearMap.restrict hg' =
      e.toLinearMap ∘ₗ (S.adjoint g).toLinearMap.restrict hg ∘ₗ e.symm.toLinearMap := by
    ext X : 1
    obtain ⟨Y, rfl⟩ := e.surjective X
    apply Subtype.ext
    change R.adjoint (p g) (e Y : R.lieAlgebra) =
      (e ⟨S.adjoint g (e.symm (e Y) : S.lieAlgebra), _⟩ : R.lieAlgebra)
    rw [← hp.lieEquiv_apply, ← hp.lieEquiv_apply]
    change _ = hp.1.lieEquiv R S (S.adjoint g (e.symm (e Y)))
    rw [e.symm_apply_apply]
    exact (hp.1.lieEquiv_adjoint R S g Y).symm
  rw [hconj, LinearMap.det_conj]

theorem weylAct_formEquiv (g : H)
    (hg : ∀ X ∈ 𝔰, S.adjoint g⁻¹ X ∈ 𝔰)
    (hg' : ∀ X ∈ 𝔱, R.adjoint (p g)⁻¹ X ∈ 𝔱) (ν : 𝔱 →ₗ[ℝ] ℂ) :
    S.weylAct 𝔰 g hg (F ν) = F (R.weylAct 𝔱 (p g) hg' ν) := by
  ext X
  change ν (e ⟨S.adjoint g⁻¹ X, _⟩) = ν ⟨R.adjoint (p g)⁻¹ (e X), _⟩
  apply congrArg ν
  apply Subtype.ext
  change (e ⟨S.adjoint g⁻¹ X, _⟩ : R.lieAlgebra) = R.adjoint (p g)⁻¹ (e X)
  rw [← hp.lieEquiv_apply, ← hp.lieEquiv_apply, ← map_inv]
  exact hp.1.lieEquiv_adjoint R S g⁻¹ X

variable [ConnectedSpace G] [ConnectedSpace H]

theorem mem_cartan_iff (g : H) : p g ∈ T₁ ↔ g ∈ T₂ := by
  rw [R.mem_compactCartanSubgroup, S.mem_compactCartanSubgroup,
    connectedComponentOfOne_eq_top, connectedComponentOfOne_eq_top]
  simp only [Subgroup.mem_top, true_and]
  constructor
  · intro h X hX
    apply (hp.1.lieEquiv R S).injective
    exact (hp.1.lieEquiv_adjoint R S g X).trans (h _ (by
      change hp.1.lieEquiv R S (⟨X,hX⟩ : 𝔰) ∈ 𝔱
      rw [hp.lieEquiv_apply]
      exact (e _).property))
  · intro h Y hY
    obtain ⟨X, hX⟩ := e.surjective ⟨Y,hY⟩
    have he : hp.1.lieEquiv R S X = Y := (hp.lieEquiv_apply X).trans (congrArg Subtype.val hX)
    rw [← he, ← hp.1.lieEquiv_adjoint R S, h _ X.property]

theorem mem_normalizer_iff (g : H) : p g ∈ N₁ ↔ g ∈ N₂ := by
  simp only [weylNormalizer, Subgroup.mem_inf, connectedComponentOfOne_eq_top,
    Subgroup.mem_top, true_and, Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    simpa only [← map_inv, ← map_mul, hp.mem_cartan_iff] using h (p x)
  · intro h x
    obtain ⟨y, rfl⟩ := hp.1.surjective x
    simpa only [← map_inv, ← map_mul, hp.mem_cartan_iff] using h y

/-- The covering homomorphism restricted to the compact Cartan normalizers. -/
def normalizerProjection : N₂ →* N₁ :=
  (p.comp (N₂).subtype).codRestrict N₁ fun n => (hp.mem_normalizer_iff n).mpr n.property

local notation "Q" => hp.normalizerProjection

theorem surjective_normalizerProjection : Function.Surjective Q := by
  intro n
  obtain ⟨g, hg⟩ := hp.1.surjective (n : G)
  exact ⟨⟨g, (hp.mem_normalizer_iff g).mp (hg.symm ▸ n.property)⟩, Subtype.ext hg⟩

omit hp [ConnectedSpace H] in
private theorem ker_iff_cartan (ht : R.IsCompactCartan 𝔱) (n : N₁) :
    n ∈ Z₁ ↔ (n : G) ∈ T₁ := by
  rw [weylConjugation_ker]
  constructor
  · intro hn
    refine ⟨n.property.1, fun X hX => R.generator_unique fun t => ?_⟩
    have hm := (compactCartanCharacterData R 𝔱 ht).1 (t • (⟨X, hX⟩ : 𝔱))
    have hc := Subgroup.mem_centralizer_iff.mp hn.2 _ hm
    change R.exp (t • X) * (n : G) = (n : G) * R.exp (t • X) at hc
    rw [← map_smul, exp_adjoint_eq, ← hc, mul_inv_cancel_right]
  · intro hn
    refine ⟨n.property.1, Subgroup.mem_centralizer_iff.mpr fun g hg => ?_⟩
    obtain ⟨Y, hY⟩ := RealReductiveGroup.exists_exp_eq_of_mem_compactCartan R ht ⟨g,hg⟩
    change R.exp (Y : R.lieAlgebra) = g at hY
    have he := R.exp_adjoint_eq (n : G) (Y : R.lieAlgebra)
    rw [hn.2 _ Y.property, hY] at he
    exact (eq_mul_inv_iff_mul_eq.mp he)

variable (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
include ht hs

theorem projection_mem_ker_iff (n : N₂) : Q n ∈ Z₁ ↔ n ∈ Z₂ := by
  rw [ker_iff_cartan ht, ker_iff_cartan hs]
  exact hp.mem_cartan_iff n

/-- Projecting normalizers induces an isomorphism of compact Weyl groups. -/
def weylEquiv (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰) :
    S.compactWeylGroup 𝔰 ≃* R.compactWeylGroup 𝔱 := by
  let h : Z₂ ≤ (Z₁).comap Q := fun n hn => (hp.projection_mem_ker_iff ht hs n).mpr hn
  refine MulEquiv.ofBijective (QuotientGroup.map Z₂ Z₁ Q h) ⟨?_, ?_⟩
  · intro x y he
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective y
    rw [QuotientGroup.map_mk, QuotientGroup.map_mk, QuotientGroup.eq,
      ← map_inv, ← map_mul, hp.projection_mem_ker_iff ht hs] at he
    exact QuotientGroup.eq.mpr he
  · exact QuotientGroup.map_surjective_of_surjective Z₂ Z₁ Q
      (QuotientGroup.mk_surjective.comp hp.surjective_normalizerProjection) h

@[simp] theorem weylEquiv_mk (n : N₂) :
    hp.weylEquiv ht hs (QuotientGroup.mk n) = QuotientGroup.mk (Q n) := rfl

end Langlands.RealReductive.IsCompactCartanCover
