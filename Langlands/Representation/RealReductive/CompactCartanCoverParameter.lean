import Langlands.Representation.RealReductive.CompactCartanCoverWeyl

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.IsCompactCartanCover
open RealReductiveGroup

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type v} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {S : RealReductiveGroup B H}

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {𝔰 : LieSubalgebra ℝ S.lieAlgebra}
  {p : H →* G} {e : 𝔰 ≃ₗ[ℝ] 𝔱} (hp : IsCompactCartanCover R S 𝔱 𝔰 p e)

local notation "T₁" => R.compactCartanSubgroup 𝔱
local notation "T₂" => S.compactCartanSubgroup 𝔰
local notation "F" => formEquiv e

variable [ConnectedSpace G] [ConnectedSpace H]
include hp

/-- The homomorphism of compact Cartan subgroups induced by the covering. -/
def cartanProjection : T₂ →* T₁ :=
  (p.comp (T₂).subtype).codRestrict T₁ fun t => (hp.mem_cartan_iff t).mpr t.property

theorem pullback_integral {ν : 𝔱 →ₗ[ℝ] ℂ} (hi : R.IsAnalyticallyIntegral 𝔱 ν) :
    S.IsAnalyticallyIntegral 𝔰 (ν ∘ₗ e.toLinearMap) := by
  obtain ⟨ξ, hc, hd⟩ := hi
  refine ⟨ξ.comp hp.cartanProjection, hc.comp ?_, fun X t ht => hd (e X) (hp.cartanProjection t) ?_⟩
  · exact (hp.1.isLocalHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  · change p t = _
    rw [ht, hp.2.2]

omit [ConnectedSpace G] [ConnectedSpace H] in
theorem rho_positiveRootsOfForm (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    (lam : 𝔱 →ₗ[ℝ] ℂ) :
    rho (S.positiveRootsOfForm 𝔰 (lam ∘ₗ e.toLinearMap)) =
      rho (R.positiveRootsOfForm 𝔱 lam) ∘ₗ e.toLinearMap := by
  change rho (S.positiveRootsOfForm 𝔰 (F lam)) = F (rho (R.positiveRootsOfForm 𝔱 lam))
  rw [hp.positiveRootsOfForm_eq ht hs]
  exact rho_image e ((compactCartanCharacterData R 𝔱 ht).2.2.1.subset fun _ h => h.1)

theorem pullback_parameter (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hl : R.IsHarishChandraParameter 𝔱 lam) (hr : R.IsRegularParameter 𝔱 lam) :
    S.IsHarishChandraParameter 𝔰 (lam ∘ₗ e.toLinearMap) ∧
      S.IsRegularParameter 𝔰 (lam ∘ₗ e.toLinearMap) := by
  have hr' : S.IsRegularParameter 𝔰 (F lam) := by
    intro β hβ
    obtain ⟨α, rfl⟩ := (F).surjective β
    have ha := (hp.isRoot_iff α).mp hβ
    obtain ⟨c, hc, he⟩ := hp.rootPairing_pos_factor ht hs ha
    rw [he]
    exact mul_ne_zero hc.ne' (hr α ha)
  refine ⟨⟨_, (compactCartanCharacterData S 𝔰 hs).2.2.2.1 _ hr', fun _ h => h.2.le, ?_⟩, hr'⟩
  have hi := R.isAnalyticallyIntegral_sub_rho_positiveRootsOfForm ht
    (compactCartanCharacterData R) (compactCartanRootNegation R) hr hl
  change S.IsAnalyticallyIntegral 𝔰 (_ - rho (S.positiveRootsOfForm 𝔰 (lam ∘ₗ e.toLinearMap)))
  rw [hp.rho_positiveRootsOfForm ht hs]
  exact hp.pullback_integral hi

end Langlands.RealReductive.IsCompactCartanCover
