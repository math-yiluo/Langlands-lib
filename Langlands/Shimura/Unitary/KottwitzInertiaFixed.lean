import Langlands.Shimura.Unitary.KottwitzScalarCoordinates
import Langlands.Shimura.Unitary.KottwitzSplitChartFactorConcordance
import Langlands.Shimura.Unitary.KottwitzGeometricChartProof

/-! # Inertia on unramified coefficient algebras of the Kottwitz chart -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

open NumberField IsDedekindDomain Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped WithZero TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzLocal
open KottwitzUnramified KottwitzDual

attribute [local instance] splitGeometricBaseAlgebra

variable {p : ℕ} [Fact p.Prime]

/-- Absolute inertia fixes every geometric evaluation of the coefficient algebra. -/
def InertiaFixed (p : ℕ) [Fact p.Prime] (S : Type*) [CommRing S] [Algebra (BaseField p) S] : Prop :=
  ∀ (e : S →ₐ[BaseField p] PadicAlgCl p) (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
    γ ∈ (PadicField.rational p).absoluteInertia (PadicField.rational p).canonicalTopologicalData →
      ∀ x, γ (e x) = e x

namespace InertiaFixed

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra (BaseField p) S] [Algebra (BaseField p) T]

theorem of_surjective (hs : InertiaFixed p S) (f : S →ₐ[BaseField p] T) (hf : Function.Surjective f) :
    InertiaFixed p T := by
  intro e γ hγ y
  obtain ⟨x,rfl⟩ := hf y
  exact hs (e.comp f) γ hγ x

theorem tensor (hs : InertiaFixed p S) (ht : InertiaFixed p T) :
    InertiaFixed p (S ⊗[BaseField p] T) := by
  intro e γ hγ x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s t =>
    let i : S →ₐ[BaseField p] S ⊗[BaseField p] T := Algebra.TensorProduct.includeLeft
    let j : T →ₐ[BaseField p] S ⊗[BaseField p] T := Algebra.TensorProduct.includeRight
    rw [show s ⊗ₜ[BaseField p] t = i s * j t by simp [i,j], map_mul, map_mul]
    exact congrArg₂ (· * ·) (hs (e.comp i) γ hγ s) (ht (e.comp j) γ hγ t)

section Places
variable (p)

private local instance baseContinuousSMul : ContinuousSMul (BaseField p) (PadicAlgCl p) := by
  apply continuousSMul_of_algebraMap
  exact (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp
    (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).symm.continuous

section Construction

variable {K : Type*} [Field K] [NumberField K]

private abbrev Places := FinitePlacesAbove K (rationalPrimePlace p)

private abbrev LocalEmbedding (q : Places (K := K) p) :=
  q.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p

private local instance localSeparable (q : Places (K := K) p) :
    Algebra.IsSeparable (BaseField p) (q.1.adicCompletion K) := by
  let : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ (BaseField p)
  infer_instance
private theorem inertiaEmbedding_isClosedEmbedding {q : Places (K := K) p}
    (f : LocalEmbedding p q) : Topology.IsClosedEmbedding f := by
  let : NontriviallyNormedField (BaseField p) :=
    Langlands.Global.AdelicSpaceLocalFields.normedField (𝓞 ℚ) ℚ (rationalPrimePlace p)
  exact LinearMap.isClosedEmbedding_of_injective (f := f.toLinearMap)
    (LinearMap.ker_eq_bot.mpr f.injective)

private theorem inertiaEmbedding_valuation_lt_one {q : Places (K := K) p}
    (f : LocalEmbedding p q) (x : q.1.adicCompletion K) :
    (PadicAlgCl.valued p).v (f x) < 1 ↔ (Valued.v x : ℤᵐ⁰) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, PadicAlgCl.valuation_coe]
  have hnorm : ‖x‖ < 1 ↔ (Valued.v x : ℤᵐ⁰) < 1 :=
    Valued.toNormedField.norm_lt_one_iff
  rw [← hnorm, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one,
    ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa only [Function.comp_def, map_pow, map_zero] using
    ((inertiaEmbedding_isClosedEmbedding p f).isEmbedding.isInducing.tendsto_nhds_iff
      (f := fun m : ℕ => x ^ m) (l := Filter.atTop) (y := 0)).symm

private theorem inertiaEmbedding_integers {q : Places (K := K) p}
    (f : LocalEmbedding p q) (x : q.1.adicCompletion K) :
    f x ∈ geometricIntegers p ↔ x ∈ q.1.adicCompletionIntegers K := by
  by_cases hx : x = 0
  · simp [hx]
  have hf : f x ≠ 0 := by
    intro h
    exact hx (f.injective (h.trans (map_zero f).symm))
  have he := inertiaEmbedding_valuation_lt_one p f x⁻¹
  rw [map_inv₀, map_inv₀, map_inv₀,
    inv_lt_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hf)),
    inv_lt_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx))] at he
  change (PadicAlgCl.valued p).v (f x) ≤ 1 ↔ (Valued.v x : ℤᵐ⁰) ≤ 1
  simpa only [not_lt] using not_congr he

variable {p} (w : FinitePlacesAbove K (rationalPrimePlace p))

private theorem rationalPrimePlace_valuation_natCast :
    (Valued.v (p : BaseField p) : ℤᵐ⁰) = WithZero.exp (-1 : ℤ) := by
  have hp0 : (p : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hspan : (rationalPrimePlace p).asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
    change (Ideal.span {(p : ℤ)}).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm = _
    simp only [Ideal.map_span, Set.image_singleton, map_natCast]
  simpa only [map_natCast] using
    (show (Valued.v (algebraMap ℚ (BaseField p) (algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ))) : ℤᵐ⁰) =
        WithZero.exp (-1 : ℤ) from by
      rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self,
        RingHom.id_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap]
      exact (rationalPrimePlace p).intValuation_singleton hp0 hspan)

/-- At an unramified place, `K_w` is unramified over `ℚ_p`, given an embedding in `ℚ̄_p`
detecting the integers. -/
theorem completion_ramificationIndex (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    (e : w.1.adicCompletion K →ₐ[BaseField p] PadicAlgCl p)
    (he : ∀ x, e x ∈ geometricIntegers p ↔ x ∈ w.1.adicCompletionIntegers K) :
    (splitPlaceField w).canonicalTopologicalData.ramificationIndex = 1 := by
  let F := splitPlaceField w
  let T := F.canonicalTopologicalData
  let v : Valuation (w.1.adicCompletion K) ℤᵐ⁰ := Valued.v
  have hI (x : F.Carrier) : F.canonicalValuation x ≤ 1 ↔ v x ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, F.canonicalValuation_coe,
      ← norm_padicAlgHom_eq F (splitPlaceAlgHom w e), ← mem_geometricIntegers_iff_norm_le_one]
    exact (he x).trans (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w.1)
  have hv : F.canonicalValuation.IsEquiv v :=
    Valuation.isEquiv_iff_val_le_one.mpr (fun {x} => hI x)
  have hdisc : T.discreteValuation = v := by
    refine discreteValuation_eq_of_vle T v (fun x y => ?_) (w.1.valuedAdicCompletion_surjective K)
    rw [F.canonicalTopologicalData_vle, ← F.canonicalValuation_coe, ← F.canonicalValuation_coe,
      NNReal.coe_le_coe]
    exact hv.le_iff_le
  change (-WithZero.log (T.discreteValuation (p : F.Carrier))).toNat = 1
  rw [hdisc]
  change (-WithZero.log (Valued.v (p : w.1.adicCompletion K) : ℤᵐ⁰)).toNat = 1
  rw [← map_natCast (FiniteExtension.completionMap (rationalPrimePlace p) w.1) p,
    FiniteExtension.valuation_completionMap, hunr w, pow_one,
    rationalPrimePlace_valuation_natCast]
  simp

variable (p)

theorem completion (w : FinitePlacesAbove K (rationalPrimePlace p))
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) : InertiaFixed p (w.1.adicCompletion K) := by
  intro e γ hγ x
  exact inertia_fixes_image_of_unramified (splitPlaceField w) (splitPlaceAlgHom w e)
    (completion_ramificationIndex w hunr e (inertiaEmbedding_integers p e)) γ hγ x

end Construction
end Places

section Extension
attribute [local instance] FrobeniusExtension.scalarAlgebra

theorem extension {l : ℕ} (D : FrobeniusExtension p l) : InertiaFixed p D.field.Carrier := by
  intro e γ hγ x
  let f : D.field.Carrier →ₐ[ℚ_[p]] PadicAlgCl p :=
    { e.toRingHom with
      commutes' := fun a => by
        have h := e.commutes ((baseFieldEquiv p).symm a)
        change e (D.baseMap ((baseFieldEquiv p).symm a)) = baseEmbedding p ((baseFieldEquiv p).symm a) at h
        simp only [FrobeniusExtension.baseMap, baseEmbedding, AlgHom.comp_apply,
          AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at h
        exact h }
  exact inertia_fixes_image_of_unramified D.field f
    ((Langlands.LocalClassField.FiniteArtinSystemExistence.ramificationIndex_eq_canonical
      _ D.localData).symm.trans D.unramified) γ hγ x

end Extension

/-- Every embedding of an inertia-fixed field has unramified image. -/
theorem ramification_eq_one (F : PadicField p) (e : F.Carrier →ₐ[ℚ_[p]] PadicAlgCl p)
    (h : ∀ γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      γ ∈ (PadicField.rational p).absoluteInertia (PadicField.rational p).canonicalTopologicalData →
        ∀ x, γ (e x) = e x) : F.canonicalTopologicalData.ramificationIndex = 1 := by
  let M := padicImageIntermediateField F e
  have hI : (PadicField.rational p).absoluteInertia (PadicField.rational p).canonicalTopologicalData ≤
      M.field.fixingSubgroup := by
    intro γ hγ
    apply (IntermediateField.mem_fixingSubgroup_iff _ γ).mpr
    rintro _ ⟨x,rfl⟩
    exact h γ hγ x
  let M' := M.asPadicField (p := p)
  let : Algebra ℚ_[p] M'.Carrier := M'.algebra
  let equiv : F.Carrier ≃ₐ[ℚ_[p]] M'.Carrier :=
    { toRingEquiv := e.equivFieldRange.toRingEquiv
      commutes' := fun y => by
        apply Subtype.ext
        exact e.commutes y }
  rw [← ramificationIndex_eq_one_of_inertia_le M hI]
  change _ = M'.canonicalTopologicalData.ramificationIndex
  unfold PadicField.TopologicalData.ramificationIndex
  rw [← map_natCast equiv, PadicField.CanonicalTransport.ord_map F M' equiv]

end InertiaFixed
end Langlands.Shimura.KottwitzLocal
