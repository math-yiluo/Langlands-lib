import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameSeries
import Langlands.Covering.KazhdanPatterson.KPTupleLinearCharacter
import Langlands.Covering.KazhdanPatterson.KPCuspidalPrincipalSeries
import Langlands.Covering.KazhdanPatterson.KPTameLiftParameter
import Langlands.Covering.KazhdanPatterson.KPFixedCentreMatching
import Langlands.Representation.RankinSelberg.HighlyRamified.UnitarySpherical

/-! # Compatibility of a cuspidal spherical tuple with scalar powers -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson
open Langlands.Correspondence Langlands.Unramified PadicField.TopologicalData

section Local
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {F : Type} [Field F]
  (e : E.Carrier ≃+* F) {r : ℕ} (z : Fin (r+1) → ℂˣ)

/-- Character on scalar matrices given by the transported tuple on the diagonal. -/
def kpTupleScalarCharacter : Fˣ →* ℂˣ :=
  ∏ i, kpTransportCharacter E e (z i)

theorem kpTupleScalarCharacter_apply (a : Fˣ) : kpTupleScalarCharacter E e z a =
    kpTupleCharacter (fun i => kpTransportCharacter E e (z i)) (fun _ => a) := by
  rw [kpTupleScalarCharacter, MonoidHom.finsetProd_apply]
  rfl

theorem kpTupleLinearSeries_scalar :
    Classification.HasScalarCharacter (kpTupleLinearSeries E e z) GeneralLinear.scalar
      (kpTupleScalarCharacter E e z) := by
  intro a x
  change principalSeriesOfTuple E z (Matrix.GeneralLinearGroup.map e.symm.toRingHom
    (Matrix.GeneralLinearGroup.scalar (Fin (r+1)) a)) x = _
  rw [Matrix.GeneralLinearGroup.map_scalar,
    RankinSelberg.HighlyRamified.principalSeriesOfTuple_hasGLCentralCharacter E z,
    MonoidHom.finsetProd_apply, kpTupleScalarCharacter, MonoidHom.finsetProd_apply]
  rfl

end Local

namespace KPTraceCoverData
open Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity CompletionPadic

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  {e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  {V : Finset (Global.FinitePlace K)} (i : KPSphericalCuspidalFamily n r e V) (w : {v // v ∉ V})

set_option quotPrecheck false
local notation "v₀" => w.val
local notation "σ₀" => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "Ω₀" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs w.val Ω

/-- On the spherical locus, the only additional central condition needed for
compatibility is triviality on the intersection with the integral lift. -/
theorem compatibleTameTuple (hw : (Sum.inl v₀ : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
    (he : Continuous (e v₀).symm)
    (heK : ∀ x : K, e v₀ (algebraMap K (FiniteCompletion K v₀) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v₀).Completion x)
    (hω : i.val.1.HasCentralCharacter ω)
    (hΩ : letI := C.topology
          IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val ω Ω)
    (hU : ∀ x : Subgroup.center (σ₀).Extension, x.val ∈ (C.tameSplit v₀ hw).lift.range → Ω₀ x = 1) :
    ∃ z : Fin (r+1) → ℂˣ, Eigenvalues.ofTuple z = i.parameters w ∧
      (kpCompletionPrincipalSeries v₀ (e v₀) z).IsIrreducible ∧
      IsCuspidalRealizationLocalComponent i.val.1 v₀
        ((kpCompletionPrincipalSeries v₀ (e v₀) z).comp (Matrix.GeneralLinearGroup.map (e v₀).toRingHom)) ∧
      IsKPTameTupleCentre (padicField v₀) (e v₀) σ₀ (C.tameSplit v₀ hw)
        (kpFinitePlace_rootsOfUnity_pow v₀) (kpFinitePlaceCoefficientCharacter hζ v₀ C.ε.val C.ε.property)
        z Ω₀ := by
  let := C.topology
  obtain ⟨z, hz, _, hi, hl⟩ := i.exists_principalSeries w
  refine ⟨z, hz, hi, hl, hΩ.finite_coefficient hζ c C.hc C.ρ C.hJ C.s C.hs v₀ C.ε.property, hU, ?_⟩
  intro a
  have hχ : Classification.HasScalarCharacter (kpCompletionPrincipalSeries v₀ (e v₀) z)
      GeneralLinear.scalar (kpTupleScalarCharacter (padicField v₀) (e v₀) z) :=
    kpTupleLinearSeries_scalar (padicField v₀) (e v₀) z
  exact (hΩ.finite_power hζ c C.hc C.ρ C.hJ C.s C.hs v₀ a
    (scalarPowerLift_mem_center σ₀ n (kpFinitePlace_rootsOfUnity_pow v₀) a)).trans
      ((hl.scalar_eq_place v₀ hω hχ he heK a).symm.trans (kpTupleScalarCharacter_apply _ _ _ a))

end KPTraceCoverData
end Langlands.KazhdanPatterson
