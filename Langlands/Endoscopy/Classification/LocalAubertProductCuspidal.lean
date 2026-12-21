import Langlands.Endoscopy.Classification.LocalAubertProduct

/-! # Cuspidality of product data via the unipotent radicals of the factors -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Langlands.Endoscopy.Classification.LocalGroup.RationalChart
open GroupScheme Aubert.General Aubert.General.RationalPointFamily SmoothRep
open Jacquet.Localization
universe a r b c

section Tensor
variable {G H Z : Type*} [Group G] [Group H] [Group Z]
    {V W Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Y] [Module ℂ Y]

private theorem invariant_zero (ρ : Representation ℂ G V) (U : Subgroup G)
    (hz : Subsingleton (Coinvariants ρ U 1)) (p : V →ₗ[ℂ] Y)
    (hp : ∀ (u : U) (v : V), p (ρ u v) = p v) (v : V) : p v = 0 := by
  have h : ∀ (u : U) (v : V), p (ρ u v) = ((1 : U →* ℂˣ) u : ℂ) • p v := by
    intro u x
    simpa using hp u x
  rw [← lift_mk ρ U 1 p h v, Subsingleton.elim (Jacquet.Localization.mk ρ U 1 v) 0, map_zero]

private theorem quotient_zero (ρ : Representation ℂ Z (V ⊗[ℂ] W)) (U : Subgroup Z)
    (hp : ∀ (v : V) (w : W), Jacquet.Localization.mk ρ U 1 (v ⊗ₜ[ℂ] w) = 0) :
    Subsingleton (Coinvariants ρ U 1) := by
  have hz : ∀ x, Jacquet.Localization.mk ρ U 1 x = 0 := by
    intro x
    refine TensorProduct.inductionOn x hp ?_
    intro t u ht hu
    rw [map_add, ht, hu, add_zero]
  constructor
  intro x y
  obtain ⟨v, rfl⟩ := mk_surjective ρ U 1 x
  obtain ⟨w, rfl⟩ := mk_surjective ρ U 1 y
  rw [hz, hz]

theorem product_coinvariants (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
    (e : Z →* G × H) (U : Subgroup Z)
    (h : (∃ S : Subgroup G, Subsingleton (Coinvariants ρ S 1) ∧
            ∀ s : S, ∃ u : U, e u = (s.val, 1)) ∨
         (∃ T : Subgroup H, Subsingleton (Coinvariants σ T 1) ∧
            ∀ t : T, ∃ u : U, e u = (1, t.val))) :
    Subsingleton (Coinvariants ((MixedProductTensor.external ρ σ).comp e) U 1) := by
  let τ := (MixedProductTensor.external ρ σ).comp e
  apply quotient_zero
  intro v w
  rcases h with ⟨S, hS, hs⟩ | ⟨T, hT, ht⟩
  · apply invariant_zero ρ S hS ((Jacquet.Localization.mk τ U 1).comp ((TensorProduct.mk ℂ V W).flip w)) _ v
    intro s x
    obtain ⟨u, hu⟩ := hs s
    have he : τ u (x ⊗ₜ[ℂ] w) = ρ s x ⊗ₜ[ℂ] w := by
      change MixedProductTensor.external ρ σ (e u) _ = _
      rw [hu, MixedProductTensor.external_tmul]
      simp
    change Jacquet.Localization.mk τ U 1 (ρ s x ⊗ₜ[ℂ] w) = Jacquet.Localization.mk τ U 1 (x ⊗ₜ[ℂ] w)
    rw [← he, mk_apply_subgroup]
    simp
  · apply invariant_zero σ T hT ((Jacquet.Localization.mk τ U 1).comp (TensorProduct.mk ℂ V W v)) _ w
    intro t y
    obtain ⟨u, hu⟩ := ht t
    have he : τ u (v ⊗ₜ[ℂ] y) = v ⊗ₜ[ℂ] σ t y := by
      change MixedProductTensor.external ρ σ (e u) _ = _
      rw [hu, MixedProductTensor.external_tmul]
      simp
    change Jacquet.Localization.mk τ U 1 (v ⊗ₜ[ℂ] σ t y) = Jacquet.Localization.mk τ U 1 (v ⊗ₜ[ℂ] y)
    rw [← he, mk_apply_subgroup]
    simp

end Tensor

variable {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (D : RationalChart k)

/-- The unipotent radicals of the proper standard parabolics in the Levi at `I`. -/
abbrev radicals (I : Finset D.Roots) (s : {s : Finset I // s ≠ Finset.univ}) :=
  (unipotent D.i D.ν (leviIndex I s.val)).subgroupOf (levi D.i D.ν I)

/-- The maximal proper subset obtained by omitting `x`. -/
def omitRoot {I : Finset D.Roots} (x : I) : {s : Finset I // s ≠ Finset.univ} :=
  ⟨Finset.univ.erase x, fun h => Finset.notMem_erase x Finset.univ (h.symm ▸ Finset.mem_univ x)⟩

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
theorem exists_omitRoot_le {I : Finset D.Roots} (s : {s : Finset I // s ≠ Finset.univ}) :
    ∃ x : I, D.radicals I (D.omitRoot x) ≤ D.radicals I s := by
  have hx : ∃ x, x ∉ s.val := by
    by_contra! h
    exact s.property (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨x, hx⟩ := hx
  have hs : s.val ⊆ (D.omitRoot x).val := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun he => hx (he ▸ hy), Finset.mem_univ _⟩
  have hu := standardUnipotent_antitone D.i D.ν standardParabolicOrder D.reductive
    D.maximal D.generic (Finset.map_subset_map.mpr hs : leviIndex I s.val ⊆
      leviIndex I (D.omitRoot x).val)
  exact ⟨x, fun _ h => hu h⟩

local notation "cuspD" => IsLeviCuspidal (parabolic D.i D.ν) (levi D.i D.ν)
  (unipotent D.i D.ν) (canonicalStandardUnipotent_isClosed D.reductive D.i D.ν D.maximal D.generic)
local notation "innerD" => isSemidirectDecomposition_in_levi D.i D.ν standardLeviIntersection
  D.reductive D.maximal D.generic

theorem cuspidal_iff_radicals (I : Finset D.Roots)
    (A : SmoothRep.{0,a,max (a+1) r} ℂ (levi D.i D.ν I)) :
    cuspD I (canonicalStandardLevi_isClosed D.i D.ν I) (innerD I) A ↔
      ∀ s, Subsingleton (Coinvariants A.representation (D.radicals I s) 1) :=
  Iff.rfl

namespace LeviProduct
variable {D} {G H : Type a} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {K : Finset D.Roots} {J : Finset K}
    {P M U : Subgroup G} {Q N V : Subgroup H}
    (F : D.LeviProduct K J P M U Q N V)

/-- The factor coordinates used in `datum`. -/
def factors : levi D.i D.ν (leviIndex K J) ≃ₜ* M × N :=
  (subgroupOfContinuousEquiv (levi_le_of_subset D.i D.ν standardLeviIntersection
    D.reductive D.maximal D.generic _ K (leviIndex_subset K J))).symm.trans
    ((GroupTransport.subgroupEquiv F.equiv F.lev).trans (HaarModulus.subgroupProdEquiv M N))

/-- The specified subgroup contains a factor radical in one of the two coordinates. -/
def CoversAt {α : Type b} {κ : Type c} (S : α → Subgroup M) (T : κ → Subgroup N)
    (W : Subgroup (levi D.i D.ν (leviIndex K J))) : Prop :=
  (∃ i, ∀ x : S i, ∃ u : W, F.factors u = (x.val, 1)) ∨
  (∃ j, ∀ y : T j, ∃ u : W, F.factors u = (1, y.val))

/-- Every proper radical in the smaller Levi contains a factor radical. -/
def Covers {α : Type b} {κ : Type c} (S : α → Subgroup M) (T : κ → Subgroup N) : Prop :=
  ∀ s, F.CoversAt S T (D.radicals (leviIndex K J) s)

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
theorem covers_of_maximal {α : Type b} {κ : Type c} {S : α → Subgroup M} {T : κ → Subgroup N}
    (h : ∀ x : leviIndex K J, F.CoversAt S T (D.radicals (leviIndex K J) (D.omitRoot x))) :
    F.Covers S T := by
  intro s
  obtain ⟨x, hx⟩ := D.exists_omitRoot_le s
  rcases h x with ⟨i, hi⟩ | ⟨j, hj⟩
  · refine .inl ⟨i, fun y => ?_⟩
    obtain ⟨u, hu⟩ := hi y
    exact ⟨⟨u, hx u.property⟩, hu⟩
  · refine .inr ⟨j, fun y => ?_⟩
    obtain ⟨u, hu⟩ := hj y
    exact ⟨⟨u, hx u.property⟩, hu⟩

theorem cuspidal {α : Type b} {κ : Type c} {S : α → Subgroup M} {T : κ → Subgroup N}
    (hc : F.Covers S T)
    (A : SmoothRep.{0,a,max (a+1) r} ℂ M) (B : SmoothRep.{0,a,max (a+1) r} ℂ N)
    (hA : ∀ i, Subsingleton (Coinvariants A.representation (S i) 1))
    (hB : ∀ j, Subsingleton (Coinvariants B.representation (T j) 1)) :
    cuspD (leviIndex K J) (canonicalStandardLevi_isClosed D.i D.ν _)
      (innerD _) (F.datum A B) := by
  rw [D.cuspidal_iff_radicals]
  intro s
  apply product_coinvariants A.representation B.representation F.factors.toMonoidHom
    (D.radicals (leviIndex K J) s)
  rcases hc s with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact .inl ⟨S i, hA i, hi⟩
  · exact .inr ⟨T j, hB j, hj⟩

/-- The product cuspidality input of `product_rank_drop`, using only
maximal radical comparisons and vanishing on the left. -/
theorem cuspidal_right (E : RationalChart k) {I : Finset E.Roots}
    (F : D.LeviProduct K J P M U (parabolic E.i E.ν I) (levi E.i E.ν I)
      (unipotent E.i E.ν I))
    {α : Type b} (S : α → Subgroup M) (A : SmoothRep.{0,a,max (a+1) r} ℂ M)
    (hA : ∀ i, Subsingleton (Coinvariants A.representation (S i) 1))
    (h : ∀ x : leviIndex K J,
      F.CoversAt S (E.radicals I) (D.radicals (leviIndex K J) (D.omitRoot x))) :
    ∀ B : SmoothRep.{0,a,max (a+1) r} ℂ (levi E.i E.ν I), B.IsIrreducible →
      IsLeviCuspidal (parabolic E.i E.ν) (levi E.i E.ν) (unipotent E.i E.ν)
        (canonicalStandardUnipotent_isClosed E.reductive E.i E.ν E.maximal E.generic)
        I (canonicalStandardLevi_isClosed E.i E.ν I)
        (isSemidirectDecomposition_in_levi E.i E.ν standardLeviIntersection
          E.reductive E.maximal E.generic I) B →
      cuspD (leviIndex K J) (canonicalStandardLevi_isClosed D.i D.ν _)
        (innerD _) (F.datum A B) :=
  fun B _ hB => F.cuspidal (F.covers_of_maximal h) A B hA ((E.cuspidal_iff_radicals I B).mp hB)

end LeviProduct
end Langlands.Endoscopy.Classification.LocalGroup.RationalChart
