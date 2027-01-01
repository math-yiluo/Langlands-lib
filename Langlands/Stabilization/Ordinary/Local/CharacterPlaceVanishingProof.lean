import Langlands.Stabilization.Ordinary.Local.CharacterPlaceVanishing
import Langlands.Stabilization.Ordinary.Local.FullPlaceTopologyProof
import Langlands.Stabilization.Ordinary.Local.RegularPlaceVanishingProof

/-! # Application of the three-place argument to the character image -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality Langlands.ClassFieldTheory.Global
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u v z

private theorem choose_support {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (V : Finset (FinitePlace F)) (W : Finset (FinitePlace E))
    {M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)} (P Q U : FullPlace M)
    (hp : P.v ∈ V) (hq : Q.v ∈ V) (hu : U.v ∈ V) (hw : ∀ w ∈ W, w.under (𝓞 F) ∈ V) :
    ∃ S : Finset (FinitePlace E), P.w.1 ∈ S ∧ Q.w.1 ∈ S ∧ U.w.1 ∈ S ∧
      (∀ w ∈ S, w.under (𝓞 F) ∈ V) ∧
      (∀ w ∈ W, ∀ σ : E ≃ₐ[F] E, finitePlaceEquiv σ.toRingEquiv w ∈ S) := by
  classical
  let A := W.biUnion fun w => Finset.univ.image
    (fun σ : E ≃ₐ[F] E => finitePlaceEquiv σ.toRingEquiv w)
  refine ⟨insert P.w.val (insert Q.w.val (insert U.w.val A)), by simp, by simp, by simp, ?_, ?_⟩
  · intro w h
    simp only [Finset.mem_insert] at h
    rcases h with rfl | rfl | rfl | h
    · rwa [finitePlacesAbove_under]
    · rwa [finitePlacesAbove_under]
    · rwa [finitePlacesAbove_under]
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp h
    rw [IdeleGaloisDescentProof.finitePlaceEquiv_under]
    exact hw y hy
  · intro w h σ
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨w, h, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩⟩)))

set_option maxHeartbeats 1200000 in
theorem characterPlaceVanishing : CharacterPlaceVanishingStatement.{u,v,z} := by
  intro F E _ _ _ _ _ _ _ V W M D _ P Q U hq hu hpq hpu hqu
    hpv hqv huv hpw hqw huw hw T _ t ι _ φ hφ
  let : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
  let := P.characterTopology t
  intro A b e k he hk hneg hsum
  obtain ⟨S, hps, hqs, hus, hs, hconj⟩ := choose_support V W P Q U hpv hqv huv hw
  obtain ⟨hgroup, hc, _, heq⟩ := fullPlaceTopology F E M D P T t
  obtain ⟨hcont, hsupp, hins⟩ := torusCoordinates F E D W
  obtain ⟨ho, hr⟩ := torusCoordinateRegularity F E M D P T t W ι φ
  have retained (Y : FullPlace M) (hsy : Y.w.1 ∈ S) (hwy : Y.w.1 ∉ W)
      (hy : P.characterTopology t = Y.characterTopology t) : Y.Retained S t b := by
    refine ⟨hsy, ?_, fun x => Subtype.ext (hins M Y hwy x)⟩
    change ∀ d, @Continuous _ _ _ (P.characterTopology t) (Y.localNorm t d)
    rw [hy]
    exact (fullPlaceTopology F E M D Y T t).2.2.1
  refine regularPlaceVanishing F E V S M D P Q U hq hu hpq hpu hqu T (coordinates D W).range
    t b (retained P hps hpw rfl) (retained Q hqs hqw (heq Q hq))
    (retained U hus huw (heq U hu)) (fun d => (hcont d).subtype_mk
      (fun x => (b (normToInvariants (adelic D) (TorusNorm.pure D x d))).property)) hs
    (fun x hi hf d => Subtype.ext (hsupp S hconj x hi hf d)) ι φ hφ (fun i => hc (φ i))
    _ (ho.preimage continuous_subtype_val) (fun a ha => (hr a).2 ((hr a).1.mp ha))
    e k he hk hneg ?_
  intro a x hv ha _ _
  exact hsum a ((hr a).1.mp ha) hv

end Langlands.Stabilization.Ordinary.Local
