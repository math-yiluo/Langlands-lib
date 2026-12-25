import Langlands.Ngo.Counting.PeriodicCosets
import Langlands.Ngo.Counting.CompletedPicardProof
import Langlands.Ngo.Counting.PicardTransportProof
import Langlands.GroupScheme.IntegralModel.RelativeComponentConstruction

/-! # Finding periodic representatives by an integral Lang correction -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel Function BaseChange.Unitary

universe u v

section
variable {G H : Type u} [Group G] [Group H] (ρ : G ≃* G) (U : Subgroup G)

private lemma periodicRepresentatives_of_lang
    (hp : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g⁻¹ * ρ^[n] g ∈ U)
    (hl : ∀ n : ℕ, 0 < n → ∀ k ∈ U, ∃ b ∈ U, k * ρ^[n] b = b) :
    HasPeriodicRepresentatives ρ U := by
  intro g
  obtain ⟨n, hn, hk⟩ := hp g
  obtain ⟨b, hb, h⟩ := hl n hn _ hk
  refine ⟨g * b, by rwa [inv_mul_cancel_left], n, hn, ?_⟩
  have hmul (i : ℕ) : ρ^[i] (g * b) = ρ^[i] g * ρ^[i] b := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [iterate_succ_apply', ih, map_mul]
  rw [mul_assoc] at h
  rw [hmul]
  exact (eq_inv_mul_iff_mul_eq.mp h.symm).symm

private lemma transferRepresentatives (s : H ≃* H) (V : Subgroup H) (f : G ≃* H)
    (hf : Semiconj f ρ s) (hU : ∀ g, f g ∈ V ↔ g ∈ U)
    (hp : HasPeriodicRepresentatives ρ U) : HasPeriodicRepresentatives s V := by
  intro a
  obtain ⟨g, rfl⟩ := f.surjective a
  obtain ⟨h, hU', n, hn, hh⟩ := hp g
  exact ⟨f h, by rw [← map_inv, ← map_mul, hU]; exact hU', n, hn,
    ((hf.iterate_right n) h).symm.trans (congrArg f hh)⟩

private lemma periodicOfRepresentatives (hp : HasPeriodicRepresentatives ρ U)
    (X : Type v) (δ : X → X) (D : X → G ⧸ U) (hi : Injective D)
    (he : ∀ m g, D m = QuotientGroup.mk g → D (δ m) = QuotientGroup.mk (ρ g))
    (m : X) : ∃ n : ℕ, 0 < n ∧ δ^[n] m = m := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (D m)
  obtain ⟨h, hh, n, hn, hf⟩ := hp g
  have hm := hg.symm.trans (QuotientGroup.eq.mpr hh)
  have hd (i : ℕ) : D (δ^[i] m) = QuotientGroup.mk (ρ^[i] h) := by
    induction i with
    | zero => exact hm
    | succ i ih => rw [iterate_succ_apply', iterate_succ_apply']; exact he _ _ ih
  refine ⟨n, hn, hi ?_⟩
  rw [hd, hf, hm]

end

private theorem profiniteZeroDimensional (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    ZeroDimensionalSpace X := by infer_instance

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2200000 in
/-- Correct a periodic coset over the completion, then change coefficients. -/
theorem periodicCosets : PeriodicCosetsStatement.{u,v} := by
  intro F E _ _ _ _ _ _ _ _ e Fr hFr L σ he τ hτ
  let frobenius := Fr.restrictNormal (inertiaFixedField F)
  refine ⟨?_, ?_, ?_⟩
  · intro a
    obtain ⟨z, rfl⟩ := e.surjective a
    rw [← hτ, he, he]
    exact completedFieldAut_integer F frobenius z
  · obtain ⟨hlift, _⟩ := (completedPoints F).2 Fr hFr
    obtain ⟨_, ⟨_, hf⟩, _⟩ := completedFixed F
    intro a
    obtain ⟨z, rfl⟩ := e.surjective a
    intro hz
    obtain ⟨x, rfl⟩ := ((hf Fr hlift).2 z).mp (e.injective ((hτ z).trans hz))
    exact ⟨x, (e.commutes x).symm⟩
  intro G _ _ N _ hN ρ U
  have : Smooth N.group.X.hom := hN
  have : ConnectedSpace (integralSpecialFibre F N.group).X.left :=
    connectedSpace_baseChange_of_geometricallyConnected N.group (IntegralModel.residueBaseMap ↥𝒪[F])
  have := profiniteZeroDimensional Gal(inertiaFixedField F/F)
  let r := rationalConjugate F L G σ
  let V := (N.baseChangeValued L).integralPoints
  have h : HasPeriodicRepresentatives r V := by
    refine periodicRepresentatives_of_lang r V (fun g => ?_) ((completedLang F Fr hFr).2 N)
    exact (IntegralModel.profiniteCosets F L _ (completedFieldGaloisAction F)
      (completedFieldAut_orbitContinuous F) G ↥𝒪[L] (completed_integer_open F)
      (N.baseChangeValued L) g).2 frobenius
  have hp := transferRepresentatives r V ρ U (rationalTransport G e)
    (rationalTransport_conjugate G e σ τ hτ) (rationalTransport_integral G e N he) h
  exact ⟨hp, periodicOfRepresentatives ρ U hp⟩

end Langlands.Ngo.Counting
