import Langlands.Endoscopy.Real.PacketStabilityStatement
import Langlands.Endoscopy.Real.ComponentCharacterExtensionProof
import Langlands.Representation.Archimedean.IndexTwoSignRestrictionProof

/-! # Stability of constituents of a separated packet lift -/

open SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u v w s t

/-- Transport the action of the second factor along an isometric equivalence
of the restriction with the constituent. -/
private theorem stableOfRestrictionEquiv {G : Type u} [Group G] [TopologicalSpace G]
    {A : Type v} [Group A] [TopologicalSpace A] {φ : A →* MulAut G} (a : A)
    (π : HilbertRepresentation.{u,w} G) (P : HilbertRepresentation.{max u v,s} (G ⋊[φ] A))
    (hu : P.IsUnitary) (e : π.Space ≃ₗᵢ[ℂ] P.Space)
    (he : ∀ g x, e (π.action g x) = P.action (inl g) (e x)) :
    ∃ U : π.Space ≃ₗᵢ[ℂ] π.Space, ∀ g x, U (π.action g x) = π.action (φ a g) (U x) := by
  let T : P.Space →ₗᵢ[ℂ] P.Space := ⟨(P.action (inr a)).toLinearMap,
    (LinearMap.norm_map_iff_inner_map_map _).mpr (hu (inr a))⟩
  have hT : Function.Surjective T := by
    intro x
    refine ⟨P.action (inr a)⁻¹ x, ?_⟩
    change (P.action (inr a) * P.action (inr a)⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  let U := (e.trans (LinearIsometryEquiv.ofSurjective T hT)).trans e.symm
  have hU (x) : e (U x) = P.action (inr a) (e x) := e.apply_symm_apply _
  refine ⟨U, fun g x => e.injective ?_⟩
  have hmul : (inr a * inl g : G ⋊[φ] A) = inl (φ a g) * inr a := by ext <;> simp
  rw [hU, he, he, hU, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hmul]

/-- A separated, twist-compatible lift forces stability of the constituent and
surjectivity of every intertwining isometric embedding into a restriction. -/
theorem packetStability : PacketStabilityStatement.{u,v,w,s,t} := by
  classical
  intro G _ _ A _ _ a ha hA φ C _ _ q hq η π hi R hlift
  obtain ⟨hr, hj, hsep, hmatch⟩ := hlift
  have haa : a * a = 1 := (hA _).resolve_right fun h =>
    ha (mul_left_cancel (h.trans (mul_one a).symm))
  let χ : A →* ℂˣ :=
    { toFun := fun b => if b = 1 then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro b c
        rcases hA b with rfl | rfl <;> rcases hA c with rfl | rfl <;> simp [haa, ha] }
  have hχ : χ a ≠ 1 := by
    intro h
    have hval := congrArg Units.val h
    norm_num [χ, ha] at hval
  let δ : (G ⋊[φ] A) →* ℂˣ := χ.comp rightHom
  have hker (p : G ⋊[φ] A) : p ∈ δ.ker ↔ p.right = 1 := by
    change χ p.right = 1 ↔ p.right = 1
    rcases hA p.right with h | h <;> simp [h, hχ, ha]
  have hindex : δ.ker.index = 2 := by
    refine δ.ker.index_eq_two_iff_exists_notMem_and.mpr ⟨inr a, fun h => ha ((hker _).mp h), ?_⟩
    intro p
    rcases hA p.right with h | h
    · exact Or.inr ((hker _).mpr h)
    · left
      apply (hker _).mpr
      change p.right * a = 1
      rw [h, haa]
  -- A sign self-twist followed by the matching equivalence would identify distinct labels.
  have hirr (ρ) : Archimedean.IsTopologicallyIrreducible ((R ρ).action.comp δ.ker.subtype) := by
    apply (Archimedean.indexTwoSignRestriction δ hindex (R ρ).action (hr ρ).1 (hr ρ).2).mpr
    rintro ⟨e, he⟩
    obtain ⟨f, hf⟩ := hmatch ρ χ
    have heq : (R ρ).IsEquivalent (R (ρ.twist χ)) := by
      refine ⟨e.trans f, fun p x => ?_⟩
      change f (e ((R ρ).action p x)) = (R (ρ.twist χ)).action p (f (e x))
      rw [he, map_smul, hf]
      rfl
    obtain ⟨c, hc⟩ := hq a
    have hlabel := congrArg (fun σ : ComponentExtension q η => σ.val c) (hsep _ _ heq)
    change ρ.val c = χ (q c) * ρ.val c at hlabel
    rw [hc] at hlabel
    exact hχ (mul_right_cancel (hlabel.symm.trans (one_mul _).symm))
  have onto (ρ) (j : π.Space →ₗᵢ[ℂ] (R ρ).Space)
      (hj' : ∀ g x, j (π.action g x) = (R ρ).action (inl g) (j x)) : Function.Surjective j := by
    let W := LinearMap.range j.toLinearMap
    have hc : IsClosed (W : Set (R ρ).Space) := j.isometry.isClosedEmbedding.isClosed_range
    have hne : W ≠ ⊥ := by
      let : Nontrivial π.Space := hi.1
      obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
      exact W.ne_bot_iff.mpr ⟨j x, ⟨x, rfl⟩, (map_ne_zero_iff j j.injective).mpr hx⟩
    change Function.Surjective j.toLinearMap
    apply LinearMap.range_eq_top.mp
    refine ((hirr ρ).2 W hc ?_).resolve_left hne
    rintro ⟨p, hp⟩ _ ⟨x, rfl⟩
    have he : inl p.left = p := by
      have h := inl_left_mul_inr_right p
      rw [(hker p).mp hp, map_one, mul_one] at h
      exact h
    refine ⟨π.action p.left x, ?_⟩
    change j (π.action p.left x) = (R ρ).action p (j x)
    rw [hj', he]
  refine ⟨?_, onto⟩
  have hcard : Nat.card A = 2 := by
    refine Nat.card_eq_two_iff.mpr ⟨1, a, ha.symm, Set.eq_univ_of_forall ?_⟩
    intro b
    exact Set.mem_insert_iff.mpr ((hA b).imp_right Set.mem_singleton_iff.mpr)
  obtain ⟨ρ⟩ := (componentCharacterExtension q hq hcard η).1
  obtain ⟨j, hj'⟩ := hj ρ
  exact stableOfRestrictionEquiv a π (R ρ) (hr ρ).2
    (LinearIsometryEquiv.ofSurjective j (onto ρ j hj')) hj'

end Langlands.Endoscopy.Real
