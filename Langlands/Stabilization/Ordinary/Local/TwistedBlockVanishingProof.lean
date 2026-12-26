import Langlands.Stabilization.Ordinary.Local.TwistedBlockVanishing
import Langlands.Stabilization.Ordinary.Local.BoundedBlockApproximationProof

/-! # Boundedness by integrality over a whole fibre of finite places -/

open Langlands.Global IsDedekindDomain
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

namespace BlockApproximation

variable {F : Type v} [Field F] {E : Type u} [Field E]
  [NumberField E] [Algebra F E] {n : ℕ}

private def pull (τ : E ≃ₐ[F] E) (v : FinitePlace E) : FinitePlace E :=
  let e := NumberField.RingOfIntegers.mapAlgEquiv τ
  HeightOneSpectrum.comap e.toRingEquiv.toRingHom e.surjective v

omit [NumberField E] in
private theorem under_pull (τ : E ≃ₐ[F] E) (v : FinitePlace E) :
    (pull τ v).under (𝓞 F) = v.under (𝓞 F) := by
  let e := NumberField.RingOfIntegers.mapAlgEquiv τ
  apply HeightOneSpectrum.ext
  ext x
  change e (algebraMap (𝓞 F) (𝓞 E) x) ∈ v.asIdeal ↔ algebraMap (𝓞 F) (𝓞 E) x ∈ v.asIdeal
  rw [e.commutes]

private theorem integral_action (τ : E ≃ₐ[F] E) (v : FinitePlace E) (x : E)
    (hx : algebraMap E (FiniteCompletion E (pull τ v)) x ∈ (pull τ v).adicCompletionIntegers E) :
    algebraMap E (FiniteCompletion E v) (τ x) ∈ v.adicCompletionIntegers E := by
  let e := NumberField.RingOfIntegers.mapAlgEquiv τ
  have hx' : (pull τ v).valuation E x ≤ 1 := by
    rw [← (pull τ v).valuedAdicCompletion_eq_valuation' x]
    exact hx
  obtain ⟨a, d, h⟩ := (pull τ v).exists_primeCompl_mul_eq_of_integer x hx'
  have hd : e d.val ∉ v.asIdeal := d.property
  have he : τ x * algebraMap (𝓞 E) E (e d.val) = algebraMap (𝓞 E) E (e a) := by
    have := congrArg τ h
    rw [map_mul] at this
    exact this
  have hv : v.valuation E (algebraMap (𝓞 E) E (e a)) ≤ 1 :=
    v.valuation_le_one (K := E) (e a)
  rw [← he, map_mul, (v.valuation_eq_one_iff_notMem (K := E)).mpr hd, mul_one] at hv
  rw [← v.valuedAdicCompletion_eq_valuation' (τ x)] at hv
  exact hv

private theorem localIntegral_action (τ : E ≃ₐ[F] E) (v : FinitePlace E) {g : RationalGL E n}
    (hg : Matrix.GeneralLinearGroup.map (algebraMap E (FiniteCompletion E (pull τ v))) g ∈
      FiniteAdelicGL.localIntegral E n (pull τ v)) :
    Matrix.GeneralLinearGroup.map (algebraMap E (FiniteCompletion E v)) (action F E n τ g) ∈
      FiniteAdelicGL.localIntegral E n v := by
  rw [FiniteAdelicGL.mem_localIntegral, ← map_inv] at hg
  rw [FiniteAdelicGL.mem_localIntegral, ← map_inv, ← map_inv]
  exact ⟨fun i j => integral_action τ v (g i j) (hg.1 i j),
    fun i j => integral_action τ v (g⁻¹ i j) (hg.2 i j)⟩

/-- Simultaneous integrality above one prime bounds all the twisted powers there. -/
theorem boundedPowers_of_integral (σ : E ≃ₐ[F] E) (g : RationalGL E n) (v : FinitePlace E)
    (hg : ∀ w : FinitePlace E, w.under (𝓞 F) = v.under (𝓞 F) →
      Matrix.GeneralLinearGroup.map (algebraMap E (FiniteCompletion E w)) g ∈
        FiniteAdelicGL.localIntegral E n w) : boundedPowers σ g v := by
  let H := integralAway (∅ : Finset (FinitePlace E)) n
    {w | w.under (𝓞 F) ≠ v.under (𝓞 F)}
  have hH (τ : E ≃ₐ[F] E) {a : RationalGL E n} (ha : a ∈ H) : action F E n τ a ∈ H := by
    intro w _ hw
    exact localIntegral_action τ w (ha _ (Finset.notMem_empty _)
      (fun h => hw (fun he => h ((under_pull τ w).trans he))))
  let K : Subgroup (RationalGL E n ⋊[action F E n] (E ≃ₐ[F] E)) :=
    { carrier := {x | x.left ∈ H}
      one_mem' := H.one_mem
      mul_mem' := fun {a b} ha hb => H.mul_mem ha (hH a.right hb)
      inv_mem' := fun {a} ha => hH a.right⁻¹ (H.inv_mem ha) }
  have hk : (⟨g, σ⟩ : RationalGL E n ⋊[action F E n] (E ≃ₐ[F] E)) ∈ K := by
    intro w _ hw
    exact hg w (not_not.mp hw)
  refine ⟨_, FiniteAdelicGL.isCompact_localIntegral E n v, fun k => ?_⟩
  exact K.zpow_mem hk k v (Finset.notMem_empty _) (fun h => h rfl)

end BlockApproximation

open BlockApproximation in
/-- Vanishing on an open locus tested on rational tuples with bounded twisted powers. -/
theorem twistedBlockVanishing : TwistedBlockVanishingStatement.{u,v,w} := by
  intro F _ _ E _ _ _ _ σ V S hS I _ n O e ho he hz
  apply (boundedBlockApproximation.{u,v,w} E S).2 F V I n O e ho he
  intro g hg
  apply hz g
  intro v hv hns i
  apply boundedPowers_of_integral
  intro w hw
  exact hg i w (fun h => hv (hw ▸ (hS w).mp h)) (fun h => hns (hw ▸ h.2))

end Langlands.Stabilization.Ordinary.Local
