import Langlands.BaseChange.Unitary.SimilitudeCentralizerLevelTransport
import Langlands.BaseChange.Unitary.SimilitudeLevelCosetsProof
import Langlands.TraceFormula.RestrictedTensor.Tail

/-! # Compactness and transport of finite centralizer levels -/
noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Filter
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

set_option maxHeartbeats 1500000
set_option maxRecDepth 2400

private theorem transport_one_way (k : Type) [Field k] [NumberField k]
    (G H : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [IsAffine H.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {S : Finset (Langlands.Global.FinitePlace k)} (U : SimilitudeTensorLevel k G S)
    (W : SimilitudeTensorLevel k H S)
    (Θ : AdelicGroupPoints k G →* AdelicGroupPoints k G)
    (Ψ : AdelicGroupPoints k H →* AdelicGroupPoints k H)
    (θ : ∀ i, PlaceGroupPoints k G i →* PlaceGroupPoints k G i)
    (hc : Continuous Θ) (ht : ∀ z i, atPlace k G i (Θ z) = θ i (atPlace k G i z))
    (x : AdelicGroupPoints k G) (y : AdelicGroupPoints k H)
    (e : twistedCentralizer Θ x ≃ₜ* twistedCentralizer Ψ y)
    (he : ∀ (v : Langlands.Global.FinitePlace k) (a b : twistedCentralizer Θ x),
      atPlace k G (.inr v) a.val = atPlace k G (.inr v) b.val →
      atPlace k H (.inr v) (e a).val = atPlace k H (.inr v) (e b).val) :
    ∀ᶠ v in cofinite, ∀ a : twistedCentralizer Θ x,
      atPlace k G (.inr v) a.val ∈ U.level v → atPlace k H (.inr v) (e a).val ∈ W.level v := by
  let K : Set (FiniteAdelicGroupPoints k G) := {z | ∀ v, finiteTensorProjection k G v z ∈ U.level v}
  let B := (split k G) ⁻¹' ({1} ×ˢ K)
  have hB : IsCompact B := (split k G).toHomeomorph.isCompact_preimage.mpr
    (isCompact_singleton.prod U.compactProduct)
  have hB' := (isClosed_twistedCentralizer Θ hc x).isClosedEmbedding_subtypeVal.isCompact_preimage hB
  have hu := (similitudeLevelCosets k H W).1 _
    (hB'.image (show Continuous (fun a => (e a).val) from continuous_subtype_val.comp e.continuous))
  filter_upwards [hu] with v hv
  intro a ha
  let z := ofPlace k G (.inr v) (atPlace k G (.inr v) a.val)
  have hz : z ∈ twistedCentralizer Θ x := by
    apply (mem_twistedCentralizer Θ x z).mpr
    apply ext_atPlace k G
    intro i
    by_cases hi : i = .inr v
    · subst i
      have h := congrArg (atPlace k G (.inr v)) ((mem_twistedCentralizer Θ x a.val).mp a.property)
      simp only [map_mul, map_inv, ht, z, atPlace_ofPlace_same] at h ⊢
      exact h
    · simp only [map_mul, map_inv, ht, z, atPlace_ofPlace_of_ne k G _ _ hi,
        map_one, inv_one, one_mul, mul_one]
  have hzB : z ∈ B := by
    change infinite k G z = 1 ∧ finite k G z ∈ K
    constructor
    · apply (RestrictedTensor.infinite_eq_one_iff _).mpr
      intro w
      exact atPlace_ofPlace_of_ne k G _ _ (by simp) _
    · intro w
      rw [finiteTensorProjection_finite]
      by_cases hw : w = v
      · subst w
        rw [show atPlace k G (.inr v) z = _ from atPlace_ofPlace_same k G _ _]
        exact ha
      · rw [show atPlace k G (.inr w) z = 1 from atPlace_ofPlace_of_ne k G (.inr v) _
            (fun h => hw (Sum.inr.inj h)) _]
        exact (U.level w).one_mem
  rw [he v a ⟨z, hz⟩ (atPlace_ofPlace_same k G _ _).symm]
  exact hv _ ⟨⟨z, hz⟩, hzB, rfl⟩

/-- The exceptional set of finite places is independent of the centralizer element. -/
theorem similitudeCentralizerLevelTransport : SimilitudeCentralizerLevelTransport := by
  intro k _ _ G H _ _ _ _ S U W Θ Ψ θ ψ hc hd ht hs x y e he
  have hf := transport_one_way k G H U W Θ Ψ θ hc ht x y e fun v a b => (he v a b).mp
  have hr := transport_one_way k H G W U Ψ Θ ψ hd hs y x e.symm fun v a b => by
    simpa only [ContinuousMulEquiv.apply_symm_apply] using (he v (e.symm a) (e.symm b)).mpr
  filter_upwards [hf, hr] with v hv hw
  intro a
  exact ⟨hv a, by simpa only [ContinuousMulEquiv.symm_apply_apply] using hw (e a)⟩

end Langlands.BaseChange.Unitary
