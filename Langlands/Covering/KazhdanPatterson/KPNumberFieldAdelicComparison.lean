import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover
import Langlands.Global.Adelic
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison

/-! # The number field adele ring in Hilbert-symbol coordinates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter IsDedekindDomain Langlands.Global NumberField ValuativeRel
open KTheory (placeCompletion finitePlaceCompletion_vle_iff)
open Langlands.ClassFieldTheory.Local (discreteLocalValuation)
open scoped RestrictedProduct

universe u

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "E" => placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "Efin" => FiniteCompletion K

/-- The integers of the adic completion at each finite place. -/
private abbrev finiteIntegers (v : Langlands.Global.FinitePlace K) :
    Set (FiniteCompletion K v) :=
  (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K v : Set (FiniteCompletion K v))

/-- The completion at every place carries its local field topology. -/
instance kpNumberFieldPlaceTopologicalSpace : ∀ v : V, TopologicalSpace (E v)
  | .inl v => inferInstanceAs (TopologicalSpace (HeightOneSpectrum.adicAbv K v).Completion)
  | .inr w => inferInstanceAs (TopologicalSpace w.Completion)

/-- The adele ring in the coordinates of the local Hilbert symbols. -/
abbrev KPNumberFieldRestrictedAdeles := Πʳ v : V, [E v, O v]

/-- The canonical isomorphism of the two completions at a finite place. -/
private def finiteComparison (v : Langlands.Global.FinitePlace K) :
    E (.inl v) ≃+* FiniteCompletion K v :=
  finitePlaceCompletionRingEquiv v

private theorem continuous_finiteComparison (v : Langlands.Global.FinitePlace K) :
    Continuous (finiteComparison (K := K) v) :=
  (finitePlaceCompletionContinuousMulEquiv v).continuous

private theorem continuous_finiteComparison_symm (v : Langlands.Global.FinitePlace K) :
    Continuous (finiteComparison (K := K) v).symm :=
  (finitePlaceCompletionContinuousMulEquiv v).symm.continuous

theorem mem_kpNumberFieldIntegralRings_iff_norm (v : Langlands.Global.FinitePlace K)
    (x : (HeightOneSpectrum.adicAbv K v).Completion) : x ∈ O (.inl v) ↔ ‖x‖ ≤ 1 := by
  change discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion x ≤ 1 ↔ _
  rw [← map_one (discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion),
    ← Valuation.vle_iff_le (discreteLocalValuation (HeightOneSpectrum.adicAbv K v).Completion),
    finitePlaceCompletion_vle_iff, norm_one]

private theorem finiteComparison_mem_iff (v : Langlands.Global.FinitePlace K) (x : E (.inl v)) :
    finiteComparison v x ∈ finiteIntegers v ↔ x ∈ O (.inl v) :=
  (finitePlaceCompletionRingEquiv_mem_integers_iff v x).trans
    ((finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K v)
      (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x).trans (mem_kpNumberFieldIntegralRings_iff_norm v x).symm)

private theorem map_finite_integral :
    ∀ᶠ v : Langlands.Global.FinitePlace K in cofinite,
      Set.MapsTo (finiteComparison v) (O (.inl v)) (finiteIntegers v) :=
  Eventually.of_forall fun v x hx => (finiteComparison_mem_iff v x).mpr hx

private def finitePart : KPNumberFieldRestrictedAdeles (K := K) →+* FiniteAdeles K :=
  RestrictedProduct.mapAlongRingHom E Efin Sum.inl Sum.inl_injective.tendsto_cofinite
    (fun v => (finiteComparison v).toRingHom) map_finite_integral

private theorem finitePart_apply (a : KPNumberFieldRestrictedAdeles (K := K))
    (v : Langlands.Global.FinitePlace K) : finitePart a v = finiteComparison v (a (.inl v)) :=
  rfl

private def fromPlaceComponents (a : Adeles K) : ∀ v : V, E v
  | .inl v => (finiteComparison v).symm (a.2 v)
  | .inr w => a.1 w

private theorem eventually_fromPlaceComponents_integral (a : Adeles K) :
    ∀ᶠ v in cofinite, fromPlaceComponents a v ∈ O v := by
  have h : ∀ᶠ v : Langlands.Global.FinitePlace K in cofinite, a.2 v ∈ finiteIntegers v := a.2.2
  rw [eventually_cofinite]
  refine ((eventually_cofinite.mp h).image Sum.inl).subset ?_
  rintro (v | w) hv
  · refine ⟨v, fun h => hv ?_, rfl⟩
    apply (finiteComparison_mem_iff v _).mp
    change finiteComparison v ((finiteComparison v).symm (a.2 v)) ∈ finiteIntegers v
    rwa [RingEquiv.apply_symm_apply]
  · exact (hv (Subring.mem_top _)).elim

private theorem adeles_ext {a b : Adeles K} (h₁ : a.1 = b.1) (h₂ : ∀ v, a.2 v = b.2 v) :
    a = b :=
  Prod.ext h₁ (FiniteAdeleRing.ext K h₂)

/-- Placewise identification with the existing full adele ring. -/
def kpNumberFieldAdeleEquiv : KPNumberFieldRestrictedAdeles (K := K) ≃+* Adeles K where
  toFun a := ((fun w => a (.inr w), finitePart a) : InfiniteAdeles K × FiniteAdeles K)
  invFun a := ⟨fromPlaceComponents a, eventually_fromPlaceComponents_integral a⟩
  left_inv a := by
    apply RestrictedProduct.ext
    rintro (v | w)
    · change (finiteComparison v).symm (finitePart a v) = a (.inl v)
      rw [finitePart_apply, RingEquiv.symm_apply_apply]
    · rfl
  right_inv a := by
    refine adeles_ext rfl fun v => ?_
    change finiteComparison v ((finiteComparison v).symm (a.2 v)) = a.2 v
    exact RingEquiv.apply_symm_apply _ _
  map_mul' a b := adeles_ext rfl fun v => by
    change finitePart (a * b) v = finitePart a v * finitePart b v
    rw [map_mul]
    rfl
  map_add' a b := adeles_ext rfl fun v => by
    change finitePart (a + b) v = finitePart a v + finitePart b v
    rw [map_add]
    rfl

/-- The comparison takes the Hilbert-coordinate scalar diagonal to the
    standard number field adele diagonal. -/
theorem kpNumberFieldAdeleEquiv_diagonal (a : K) :
    kpNumberFieldAdeleEquiv (kpNumberFieldAdeleDiagonal a) = diagonal K a := by
  refine adeles_ext rfl fun v => ?_
  change finitePlaceCompletionRingEquiv v (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion a) =
    algebraMap K (FiniteCompletion K v) a
  rw [finitePlaceCompletionRingEquiv_toCompletion, FinitePlace.embedding_apply]
  rfl

private theorem continuous_finitePart : Continuous (finitePart (K := K)) := by
  change Continuous (RestrictedProduct.mapAlong E Efin Sum.inl Sum.inl_injective.tendsto_cofinite
    (fun v => finiteComparison v) map_finite_integral)
  exact RestrictedProduct.mapAlong_continuous E Efin Sum.inl Sum.inl_injective.tendsto_cofinite
    (fun v => finiteComparison v) map_finite_integral continuous_finiteComparison

private theorem continuous_kpNumberFieldAdeleEquiv :
    Continuous (kpNumberFieldAdeleEquiv (K := K)) := by
  change Continuous fun a : KPNumberFieldRestrictedAdeles (K := K) =>
    ((fun w => a (.inr w), finitePart a) : InfiniteAdeles K × FiniteAdeles K)
  refine Continuous.prodMk ?_ continuous_finitePart
  change Continuous fun a : KPNumberFieldRestrictedAdeles (K := K) =>
    ((fun w => a (.inr w) : ∀ w : NumberField.InfinitePlace K, w.Completion))
  exact continuous_pi fun w => RestrictedProduct.continuous_eval (Sum.inr w)

private def cofinitePlaceLevel (S : Set (Langlands.Global.FinitePlace K)) : Set V :=
  {v | Sum.elim (· ∈ S) (fun _ => True) v}

omit [NumberField K] in
private theorem cofinite_le_principal_cofinitePlaceLevel (S : Set (Langlands.Global.FinitePlace K))
    (hS : cofinite ≤ 𝓟 S) : cofinite ≤ 𝓟 (cofinitePlaceLevel S) := by
  apply le_principal_iff.mpr
  rw [mem_cofinite]
  refine ((mem_cofinite.mp (le_principal_iff.mp hS)).image Sum.inl).subset ?_
  rintro (v | w) hv
  · exact ⟨v, hv, rfl⟩
  · exact (hv trivial).elim

private def fromPlaceComponentsOnLevel (S : Set (Langlands.Global.FinitePlace K))
    (a : InfiniteAdeles K × (Πʳ v, [Efin v, finiteIntegers v]_[𝓟 S])) :
    Πʳ v : V, [E v, O v]_[𝓟 (cofinitePlaceLevel S)] :=
  ⟨fun v => match v with
    | .inl v => (finiteComparison v).symm (a.2 v)
    | .inr w => a.1 w, by
    apply eventually_principal.mpr
    rintro (v | w) hv
    · apply (finiteComparison_mem_iff v _).mp
      change finiteComparison v ((finiteComparison v).symm (a.2 v)) ∈ finiteIntegers v
      rw [RingEquiv.apply_symm_apply]
      exact (eventually_principal.mp a.2.2) v hv
    · exact Subring.mem_top _⟩

private theorem continuous_fromPlaceComponentsOnLevel (S : Set (Langlands.Global.FinitePlace K)) :
    Continuous (fromPlaceComponentsOnLevel (K := K) S) := by
  apply RestrictedProduct.continuous_rng_of_principal.mpr
  apply continuous_pi
  rintro (v | w)
  · exact (continuous_finiteComparison_symm v).comp
      ((RestrictedProduct.continuous_eval v).comp continuous_snd)
  · exact (continuous_apply w).comp continuous_fst

private theorem continuous_kpNumberFieldAdeleEquiv_symm :
    Continuous (kpNumberFieldAdeleEquiv (K := K)).symm := by
  change Continuous fun a : InfiniteAdeles K × (Πʳ v, [Efin v, finiteIntegers v]) =>
    (kpNumberFieldAdeleEquiv (K := K)).symm a
  refine (RestrictedProduct.continuous_dom_prod_left (R := Efin) (A := finiteIntegers (K := K))
    (fun v => Valued.isOpen_valuationSubring _)).mpr fun S hS => ?_
  have he : (fun a : InfiniteAdeles K × (Πʳ v, [Efin v, finiteIntegers v]) =>
      (kpNumberFieldAdeleEquiv (K := K)).symm a) ∘
      Prod.map id (RestrictedProduct.inclusion Efin finiteIntegers hS) =
      RestrictedProduct.inclusion E (fun v => (O v : Set (E v)))
        (cofinite_le_principal_cofinitePlaceLevel S hS) ∘
        fromPlaceComponentsOnLevel S := by
    funext a
    apply RestrictedProduct.ext
    rintro (v | w) <;> rfl
  rw [he]
  exact (RestrictedProduct.continuous_inclusion _).comp (continuous_fromPlaceComponentsOnLevel S)

/-- The adele ring comparison preserves the restricted-product topology. -/
def kpNumberFieldAdeleHomeomorph : KPNumberFieldRestrictedAdeles (K := K) ≃ₜ Adeles K where
  toEquiv := kpNumberFieldAdeleEquiv.toEquiv
  continuous_toFun := continuous_kpNumberFieldAdeleEquiv
  continuous_invFun := continuous_kpNumberFieldAdeleEquiv_symm

end Langlands.KazhdanPatterson
