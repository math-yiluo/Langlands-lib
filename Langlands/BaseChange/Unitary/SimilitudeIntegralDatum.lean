import Langlands.BaseChange.Unitary.SimilitudeEtalePlace
import Langlands.BaseChange.Unitary.SimilitudeIntegralChart
import Langlands.BaseChange.Unitary.SimilitudeFieldRealization

/-! # Integral realizations with a varying prescribed place -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Shimura
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.FiniteUnitary
open Langlands.Shimura.KottwitzLocal.RelativeCM
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.BaseChange.Unitary

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l) (v : Langlands.Global.FinitePlace k)

/-- Data for using `v` as the prescribed place, keeping all auxiliary places fixed. -/
structure SimilitudeIntegralDatum where
  prime : ℕ
  [isPrime : Fact prime.Prime]
  above : v.asIdeal.LiesOver (rationalPrimePlace prime).asIdeal
  cm : IsUnramifiedAt (rationalPrimePlace prime) M
  cyclic : IsUnramifiedAt (rationalPrimePlace prime) L
  stabilizer : D.v₁ ≠ v
  division : D.vD ≠ v
  parity : ∀ h : 2 ∣ n, (D.parityPlace h).choose ≠ v
  q : LocalAlgebra k B v ≃ₐ[FiniteCompletion k v] Matrix (Fin n) (Fin n) (LocalCenter k M v)
  center : ∀ z, q (localCenterMap k M B v z) = Matrix.scalar (Fin n) z
  adj : ∀ x, q (localInvolution D.involution v x) = maxWittAdjoint (localConjugation k M v) n (q x)
  integral : ∀ x, HasIntegralCoordinates D.basis v x ↔ ∀ (i j : Fin n) (w : FinitePlacesAbove M v),
    finiteTensorMap v (q x i j) w ∈ w.1.adicCompletionIntegers M

namespace SimilitudeIntegralDatum

theorem eventually_nonempty : ∀ᶠ u in cofinite, Nonempty (SimilitudeIntegralDatum D u) := by
  let : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ k)
  let : IsScalarTower ℚ k B := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : IsScalarTower ℚ M B := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : Algebra.IsCentral M B := D.central
  let : IsSimpleRing B := D.simple
  let : FiniteDimensional k B := Module.Finite.of_basis D.basis
  let : FiniteDimensional M B := Module.Finite.of_restrictScalars_finite k M B
  have hq := IntegralBasis.eventually_integral_chart D.involution D.basis D.rank_pos
    (D.degree.trans (pow_two n))
  have he : ∀ᶠ u : Langlands.Global.FinitePlace k in cofinite,
      ∀ h : 2 ∣ n, (D.parityPlace h).choose ≠ u := by
    by_cases h : 2 ∣ n
    · filter_upwards [eventually_cofinite_ne (D.parityPlace h).choose] with u hu
      exact fun _ => hu.symm
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hu := tendsto_under_cofinite (K := ℚ) (L := k)
  filter_upwards [hq, he, eventually_cofinite_ne D.v₁, eventually_cofinite_ne D.vD,
    hu.eventually (eventually_ramificationIdx_eq_one ℚ M),
    hu.eventually (eventually_ramificationIdx_eq_one ℚ L)] with u hq' hp h₁ hD hm hl
  obtain ⟨q,hc,ha,hi⟩ := hq'
  let r := Rat.HeightOneSpectrum.primesEquiv (u.under (𝓞 ℚ))
  let : Fact r.val.Prime := ⟨r.2⟩
  have hr : u.under (𝓞 ℚ) = rationalPrimePlace r.val :=
    (Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply _).symm
  have hv : u.asIdeal.LiesOver (u.under (𝓞 ℚ)).asIdeal := liesOver_under u
  have hm' : IsUnramifiedAt (u.under (𝓞 ℚ)) M := fun w => hm w.1 w.2
  have hl' : IsUnramifiedAt (u.under (𝓞 ℚ)) L := fun w => hl w.1 w.2
  rw [hr] at hv hm' hl'
  exact ⟨⟨r.val, hv, hm', hl', h₁.symm, hD.symm, hp, q, hc, ha, hi⟩⟩

variable {D v} (A : SimilitudeIntegralDatum D v)

/-- Move the prescribed place without changing the groups, the bases or the automorphism. -/
def prescribed : SimilitudeStableBaseChangeGlobalDatum k M L B n l :=
  { D with
    v₀ := v
    stabilizer_ne := A.stabilizer
    division_ne := ⟨A.division, D.division_ne.2⟩
    quasiSplitAtPrescribed := ⟨A.q, A.center, A.adj⟩
    parityPlace := fun h => by
      obtain ⟨a, _, ha⟩ := (D.parityPlace h).choose_spec
      exact ⟨_, a, A.parity h, ha⟩ }

local instance primeFact : Fact A.prime.Prime := A.isPrime
local instance charZero : CharZero (FiniteCompletion k v) := Algebra.charZero_of_charZero k _
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

/-- The place viewed over the rational prime. -/
abbrev place : FinitePlacesAbove k (rationalPrimePlace A.prime) := ⟨v, A.above⟩

/-- The unramified matrix datum at this place. -/
abbrev model : UnramifiedSimilitudeDatum.{0,0,0,0,0,0} (FiniteCompletion k v) n :=
  EtalePlace.datum A.place n A.cm A.cyclic D.generator D.cyclic

variable [NeZero n]

/-- The scalar, CM and cyclic identifications for this model. -/
def charts : SimilitudeRealizationCharts A.prescribed A.model where
  α := RingEquiv.refl _
  β := (IntegralBasis.centerEquiv A.place M).symm.toRingEquiv
  e := (EtalePlace.tensor A.place A.cyclic).symm.toRingEquiv
  continuous := continuous_id
  continuous_symm := continuous_id
  scalar := (IntegralBasis.centerEquiv A.place M).symm.commutes
  conjugation z := by
    let b := IntegralBasis.centerEquiv A.place M
    obtain ⟨x, rfl⟩ := b.surjective z
    change b.symm _ = localConjugation k M v (b.symm (b x))
    rw [AlgEquiv.symm_apply_apply]
    apply (b.symm_apply_eq).mpr
    exact funext fun w => (IntegralBasis.conjugation_entry A.place x w).symm
  upperScalar := (EtalePlace.tensor A.place A.cyclic).symm.commutes
  generator z := by
    let e := EtalePlace.tensor A.place A.cyclic
    obtain ⟨x, rfl⟩ := e.surjective z
    change e.symm (EtalePlace.generator A.place A.cyclic D.generator (e x)) =
      realizedUpperScalarAction A.prescribed (e.symm (e x))
    unfold e
    rw [EtalePlace.generator_tensor, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
    rfl

end SimilitudeIntegralDatum
end Langlands.BaseChange.Unitary
