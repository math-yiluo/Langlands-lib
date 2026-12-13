import Langlands.Covering.KazhdanPatterson.KPAdelicDiscreteSpectrum
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.Representation.Unitary.IrreducibleIntertwining

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Analysis Langlands.Global MeasureTheory

/-- A class of irreducibles stable under isometric equivalence admits an orthogonal
family with dense sum that contains any specified member. The equivalences in the
stability condition are extended by zero on the orthogonal complement. -/
theorem exists_orthogonal_packet {H E : Type*} [Group H] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : Representation ℂ H E) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (P : Set (Submodule ℂ E)) (hi : ∀ X ∈ P, IsIrreducibleSubrepresentation ρ X)
    (ht : ∀ X ∈ P, ∀ Y, IsIrreducibleSubrepresentation ρ Y → ∀ T : E →L[ℂ] E,
      (∀ g x, T (ρ g x) = ρ g (T x)) → (∀ x ∈ X, ‖T x‖ = ‖x‖) →
      X.map T.toLinearMap = Y → Y ∈ P)
    {V : Submodule ℂ E} (hV : V ∈ P) :
    ∃ A : Set (Submodule ℂ E), V ∈ A ∧ A ⊆ P ∧ A.Pairwise (fun X Y => X ⟂ Y) ∧
      ∀ X ∈ P, X ≤ (sSup A).topologicalClosure := by
  obtain ⟨B, hv, hb, ho, hd⟩ := exists_orthogonal_irreducible_family_mem ρ hρ (hi V hV)
  let A := B ∩ P
  refine ⟨A, ⟨hv, hV⟩, Set.inter_subset_right, ho.mono Set.inter_subset_left, ?_⟩
  intro X hx
  have : CompleteSpace X := (hi X hx).1.completeSpace_coe
  have outside (Y) (hy : Y ∈ B) (hp : Y ∉ P) : Y ≤ Xᗮ := by
    intro y hY
    rw [Submodule.mem_orthogonal]
    intro x hX
    by_contra hn
    obtain ⟨u, hu⟩ := exists_linearIsometryEquiv_of_inner_ne_zero ρ hρ (hi X hx) (hb Y hy)
      (.id ℂ E) (.id ℂ E) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      ⟨x, hX, y, hY, hn⟩
    let T := Y.subtypeL ∘L u.toLinearIsometry.toContinuousLinearMap ∘L X.orthogonalProjectionOnto
    have he (z : X) : T z = (u z : E) := by simp [T]
    apply hp
    refine ht X hx Y (hb Y hy) T (fun g z => ?_) (fun z hz => ?_) ?_
    · exact hu g (X.orthogonalProjectionOnto z) (X.orthogonalProjectionOnto (ρ g z))
        (starProjection_map_comm ρ hρ (hi X hx).2.2.1 g z)
    · rw [show T z = _ from he ⟨z, hz⟩]
      exact u.norm_map ⟨z, hz⟩
    · refine le_antisymm ?_ ?_
      · rintro _ ⟨z, _, rfl⟩
        exact (u (X.orthogonalProjectionOnto z)).property
      · intro w hw
        obtain ⟨z, hz⟩ := u.surjective ⟨w, hw⟩
        exact ⟨z, z.property, (he z).trans (congrArg Subtype.val hz)⟩
  let K := (sSup A).topologicalClosure
  have : CompleteSpace K := (sSup A).isClosed_topologicalClosure.completeSpace_coe
  have hK : K ≤ discretePart ρ := by
    rw [← hd]
    exact Submodule.topologicalClosure_mono (sSup_le fun Y hy => le_sSup hy.1)
  intro x hX
  let r := x - K.starProjection x
  have hr : r ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  have hro : discretePart ρ ≤ (ℂ ∙ r)ᗮ := by
    rw [← hd]
    refine Submodule.topologicalClosure_minimal _ (sSup_le fun Y hy => ?_) (Submodule.isClosed_orthogonal _)
    intro y hY
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    by_cases hp : Y ∈ P
    · exact (Submodule.mem_orthogonal _ _).mp hr y
        ((sSup A).le_topologicalClosure (le_sSup (s := A) ⟨hy, hp⟩ hY))
    · have hKY : K ≤ Yᗮ := by
        refine Submodule.topologicalClosure_minimal _ (sSup_le fun Z hz => ?_) Y.isClosed_orthogonal
        exact (ho hz.1 hy (fun h => hp (h ▸ hz.2))).le
      have hyX := (Submodule.isOrtho_iff_le.mpr (outside Y hy hp)).ge hX
      exact (Submodule.mem_orthogonal _ _).mp
        (Yᗮ.sub_mem hyX (hKY (K.starProjection_apply_mem x))) y hY
  have hrd : r ∈ discretePart ρ := (discretePart ρ).sub_mem (le_discretePart ρ (hi X hx) hX)
    (hK (K.starProjection_apply_mem x))
  have he : x - K.starProjection x = 0 := inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hro hrd))
  exact (sub_eq_zero.mp he).symm ▸ K.starProjection_apply_mem x

attribute [local instance] trivialCoefficientAction

/-- Transport local isotypicity along an ambient intertwiner isometric on the summand. -/
theorem IsKPL2RightTranslationIsotypic.map_isometry
    {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
    [CommGroup A]
    {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A}
    {σ : RationalGL K r →* D.cocycle.Extension}
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
    {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ G W} {j : G →* D.cocycle.Extension} {X : Submodule ℂ (Lp ℂ 2 ν)}
    (h : IsKPL2RightTranslationIsotypic ν hν τ j X) (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (ht : ∀ g x, T (kpL2RightAction ν hν g x) = kpL2RightAction ν hν g (T x))
    (hn : ∀ x ∈ X, ‖T x‖ = ‖x‖) :
    IsKPL2RightTranslationIsotypic ν hν τ j (X.map T.toLinearMap) := by
  let Hom (Y : Submodule ℂ (Lp ℂ 2 ν)) : Set (W →ₗ[ℂ] Lp ℂ 2 ν) :=
    {S | (∀ x, S x ∈ Y) ∧ ∀ g x, S (τ g x) = kpL2RightAction ν hν (j g) (S x)}
  have trans (S) (hS : S ∈ Hom X) : T.toLinearMap.comp S ∈ Hom (X.map T.toLinearMap) := by
    refine ⟨fun x => ⟨_, hS.1 x, rfl⟩, fun g x => ?_⟩
    change T (S (τ g x)) = kpL2RightAction ν hν (j g) (T (S x))
    rw [hS.2, ht]
  obtain ⟨⟨S, hS, hne⟩, hcl⟩ := h
  refine ⟨⟨_, trans S hS, fun he => hne ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro x
    have hz : T (S x) = 0 := LinearMap.congr_fun he x
    exact norm_eq_zero.mp ((hn _ (hS.1 x)).symm.trans (by rw [hz, norm_zero]))
  · refine (Submodule.map_mono hcl).trans ((Submodule.topologicalClosure_map T _).trans
      (Submodule.topologicalClosure_mono ?_))
    rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun R => iSup_le fun hr => ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_iSup_of_mem (T.toLinearMap.comp R)
      (Submodule.mem_iSup_of_mem (trans R hr) ⟨x, rfl⟩)

end Langlands.KazhdanPatterson
