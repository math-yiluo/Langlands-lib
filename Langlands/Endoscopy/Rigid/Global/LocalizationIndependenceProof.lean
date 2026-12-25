import Langlands.Endoscopy.Rigid.Global.LocalizationIndependenceStatement

/-! # Independence of localization from the localizing map: proof

Kaletha, *Global rigid inner forms*, §3.6, after (3.20). Two localizing maps
differ by a continuous crossed homomorphism of the local Galois group into the
global band. Under the local vanishing hypothesis it is a coboundary, which
makes the two maps band-conjugate.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois

universe u w w'

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {v : Place F} {E : PExtension ι}
  {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}

/-- The band coordinate of `L'(w) L(w)⁻¹` is a continuous function on `W`. -/
theorem LocalizingMap.exists_difference (L L' : LocalizingMap v E W) :
    ∃ q : W.carrier → P ι (AlgebraicClosure F), Continuous q ∧
      ∀ w, E.incl (q w) = L'.map w * (L.map w)⁻¹ := by
  have hm (w : W.carrier) : ∃ p, E.incl p = L'.map w * (L.map w)⁻¹ := by
    have h : L'.map w * (L.map w)⁻¹ ∈ E.proj.toMonoidHom.ker := by
      rw [MonoidHom.mem_ker]
      change E.proj (L'.map w * (L.map w)⁻¹) = 1
      rw [map_mul, map_inv, L.proj_map, L'.proj_map, mul_inv_cancel]
    rw [← E.range_incl] at h
    exact h
  choose q hq using hm
  refine ⟨q, ?_, hq⟩
  apply (E.incl.continuous.isClosedEmbedding E.injective_incl).isEmbedding.continuous_iff.mpr
  change Continuous fun w => E.incl (q w)
  simp only [hq]
  exact L'.map.continuous.mul L.map.continuous.inv

/-- Under continuous local vanishing any two localizing maps are band-conjugate. -/
theorem bandConjugate_of_localBandH1Vanishes (hv : LocalBandH1Vanishes ι v)
    (L L' : LocalizingMap v E W) : BandConjugate L L' := by
  obtain ⟨q, hqc, hq⟩ := L.exists_difference L'
  have hmul (w w' : W.carrier) : q (w * w') = q w * decomp ι v (W.proj w) • q w' := by
    have h1 : E.incl (decomp ι v (W.proj w) • q w') =
        L'.map w * E.incl (q w') * (L'.map w)⁻¹ := by
      rw [← L'.proj_map, E.conj_incl]
    apply E.injective_incl
    rw [mul_comm (q w), map_mul, h1, hq, hq, hq, map_mul, map_mul, mul_inv_rev]
    group
  have hincl (x) : q (W.incl x) = 1 := by
    apply E.injective_incl
    rw [hq, L.map_incl, L'.map_incl, mul_inv_cancel, map_one]
  have hfib (w w' : W.carrier) (h : W.proj w = W.proj w') : q w = q w' := by
    have hk : w⁻¹ * w' ∈ W.incl.range := by
      rw [W.range_incl, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    obtain ⟨x, hx⟩ := hk
    rw [show w' = w * W.incl x by rw [hx, mul_inv_cancel_left], hmul, hincl, smul_one, mul_one]
  let c : Gal(AlgebraicClosure (Completion v)/Completion v) → P ι (AlgebraicClosure F) :=
    fun σ => q (Function.surjInv W.surjective_proj σ)
  have hc (w : W.carrier) : c (W.proj w) = q w :=
    hfib _ _ (Function.surjInv_eq W.surjective_proj _)
  have : T2Space Gal(AlgebraicClosure (Completion v)/Completion v) := krullTopology_t2
  have hcc : Continuous c := by
    refine ((W.continuous_proj.isClosedMap).isQuotientMap W.continuous_proj
      W.surjective_proj).continuous_iff.mpr ?_
    rw [show c ∘ W.proj = q from funext hc]
    exact hqc
  have hcross (σ τ) : c (σ * τ) = c σ * decomp ι v σ • c τ := by
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    obtain ⟨w', rfl⟩ := W.surjective_proj τ
    rw [← map_mul, hc, hc, hc, hmul]
  obtain ⟨p, hp⟩ := hv c hcc hcross
  refine ⟨p, fun w => ?_⟩
  have h1 : L'.map w = E.incl (q w) * L.map w := by rw [hq, inv_mul_cancel_right]
  have h2 : E.incl (decomp ι v (W.proj w) • p) = L.map w * E.incl p * (L.map w)⁻¹ := by
    rw [← L.proj_map, E.conj_incl]
  rw [h1, ← hc, hp, map_mul, map_inv, h2]
  group

/-- Kaletha, *Global rigid inner forms*, §3.6 after (3.20): under continuous local
vanishing, localization does not depend on the choice of localizing map. -/
theorem localizationIndependence : LocalizationIndependence.{u, w, w'} := by
  intro F _ _ ι v hv E W L L'
  have h := bandConjugate_of_localBandH1Vanishes hv L L'
  exact ⟨h, fun f => ⟨localizationModCenter_congr f h, localization_congr f h⟩⟩

end Langlands.Endoscopy.Rigid.Global
