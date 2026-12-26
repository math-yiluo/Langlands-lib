import Langlands.Stabilization.Ordinary.Local.StableRegularLift
import Langlands.Stabilization.Ordinary.Local.GeometricRegularTransportProof
import Langlands.Stabilization.Ordinary.Local.LeviOrbitalDetectionProof
import Langlands.Stabilization.Ordinary.Local.StableOrbitalMatchingProof

/-! # Stable regular lifts by descent of the local quotient -/

open CategoryTheory Filter Topology Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s u v

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

private theorem finite_local_transfer {A B : Tests.{u,v}} {L : Filter A.Index}
    {L' : Filter B.Index} [FiniteDimensional ℂ (LocalTests A L)]
    (T : A.Q →ₗ[ℂ] B.Q) (hs : Function.Surjective T)
    (hv : vanishing A L ≤ (vanishing B L').comap T) :
    FiniteDimensional ℂ (LocalTests B L') := by
  apply FiniteDimensional.of_surjective ((vanishing A L).mapQ (vanishing B L') T hv)
  intro y
  obtain ⟨b, rfl⟩ := (vanishing B L').mkQ_surjective y
  obtain ⟨a, rfl⟩ := hs b
  exact ⟨(vanishing A L).mkQ a, rfl⟩

private theorem map_regular_rows {A B : Tests.{u,v}} {m : Matching A B}
    {T : A.Q →ₗ[ℂ] B.Q} (ht : m.IsTransfer T) {W : Set B.Index} {U : Set A.Index}
    (hw : W ⊆ m.regular) (hs : ∀ k : m.regular, k.val ∈ W → ∀ z ∈ (m.coeff k).support, z ∈ U) :
    (regularSpan B W).map T.dualMap ≤ regularSpan A U := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  change T.dualMap (B.eval i) ∈ regularSpan A U
  rw [dualMap_eval ht ⟨i, hw hi⟩]
  exact (regularSpan A U).sum_mem fun z hz => (regularSpan A U).smul_mem _
    (Submodule.subset_span ⟨z, hs ⟨i, hw hi⟩ hi z hz, rfl⟩)

theorem stableRegularLift : StableRegularLiftStatement.{s} := by
  intro F _ _ v H G j hj m hc hm D Y _ p hp hgeo c L R A B T ht hfd
  obtain ⟨_, hd, S, _, huniq, _, hsurj, hinv⟩ := stableOrbitalMatching.{s} F v H m hc D
  obtain rfl := huniq T ht
  obtain ⟨hrow, hnear⟩ := hinv Y p hgeo
  obtain ⟨hn, _, hcomm⟩ := hnear (𝓝 c)
  have hfin : FiniteDimensional ℂ (LocalTests B L) :=
    finite_local_transfer (L := L) T hsurj fun _ hf => hn.transfer_vanishing ht (hd L) hf
  refine ⟨hfin, ?_⟩
  intro g hg U hU
  obtain ⟨h, hh⟩ := exists_germ B L
  obtain ⟨U', hU', he⟩ := @hcomm hfd g h hg hh
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp (inter_mem hU hU')
  refine ⟨V, hV, fun _ hi => (hsub hi).1, ?_⟩
  let W := p ⁻¹' V ∩ R
  have hreg : ∀ i (x y : H.Reg i), geometricConjugate (Iso.refl (H.C i).G) x.val y.val →
      (Sigma.mk i y ∈ R) = (Sigma.mk i x ∈ R) := by
    intro i x y hxy
    exact propext (geometricRegularTransport _ (H.C i) (G i) (j i) _ _
      x.property.1 y.property.1 hxy).symm
  constructor
  · apply map_regular_rows ht (fun _ _ => Set.mem_univ _)
    intro k hk z hz
    have hr := stableRows_support m hc D Prop (fun a => a ∈ R) hreg k z hz
    refine ⟨?_, hr.symm ▸ hk.2⟩
    change p z ∈ V
    rw [hrow k z hz]
    exact hk.1
  · have hdet : Detects B L R := (leviOrbitalDetection F v H G j hj m hc hm Y p hp c).2 D
    have hspan : (regularSpan B W).map h = geometricAt B L :=
      hh.map_regularSpan hdet (preimage_mem_comap hV)
    have heq (δ : Dist B) (hδ : δ ∈ regularSpan B W) :
        g (T.dualMap δ) = T.dualMap (h δ) := by
      apply he δ
      exact Submodule.span_mono (Set.image_mono (show W ⊆ U' from fun _ hi => (hsub hi.1).2)) hδ
    rw [← hspan]
    apply le_antisymm
    · rintro _ ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩
      exact ⟨h δ, ⟨δ, hδ, rfl⟩, (heq δ hδ).symm⟩
    · rintro _ ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩
      exact ⟨T.dualMap δ, ⟨δ, hδ, rfl⟩, heq δ hδ⟩

end Langlands.Stabilization.Ordinary.Local
