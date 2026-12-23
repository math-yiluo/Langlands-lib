import Langlands.Endoscopy.EllipticSL2.PadicRegular
import Langlands.Endoscopy.EllipticSL2.OrbitalInversion
import Langlands.Endoscopy.EllipticSL2.TateIntegral

/-! # Prescribing individual rational orbital integrals over a p-adic field -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

open _root_.Langlands.Endoscopy.EllipticSL2.Geometric

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField torus_isTopologicalGroup
attribute [local instance high] torusTopology

local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]

section OneTorus

variable {d : F.Carrier} [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)]
  (dt : Measure (Torus d)) (ψ : NontrivialAdditiveCharacter F) (t : F.Carrierˣ)
  (f f₀ : SchwartzBruhat (SL(2, F.Carrier))) (g : SchwartzBruhat (Torus d))

local notation "hl" => And.left ((And.left localStatement) F.Carrier d)
local notation "vF" => residueNormalizedAbsoluteValue F.Carrier
local notation "Λ" => padicLambda d ψ

/-- The orbital values obtained by inverting the geometric stable integral of `f₀`
and a prescribed transferred test `g`, for all compatible quotient measures. -/
def PrescribesPadicOrbits : Prop :=
  ∀ (K : Type) [Field K] [Algebra F.Carrier K] [IsGalois F.Carrier K] [IsAlgClosed K]
    (z : Torus d) (hz : z.val.val.im ≠ 0) (u : F.Carrierˣ) (hu : u ∉ normSubgroup d)
    (ν : OrbitMeasures z u), CompatibleOrbits μ dt ν → ∀ i : Bool,
      orbitValue ν f i = orbitFromTransfer vF Λ t z
        (stableIntegral K ν f₀ hl hz hu) (g z) (orbitRep z u i)

variable [BorelSpace (Torus d)] [dt.IsHaarMeasure] {z : Torus d} (hz : z.val.val.im ≠ 0)
  {u : F.Carrierˣ} (hu : u ∉ normSubgroup d) (ν : OrbitMeasures z u) (hν : CompatibleOrbits μ dt ν)

include hz hu hν in
theorem padicTransfer_eq_difference :
    padicTransfer d ψ μ dt t f z = normWeight d (t : F.Carrier) *
      (baseFactor vF Λ z * orbitalDifference ν f) := by
  obtain ⟨m, hm⟩ := exists_regularMeasures u μ dt
  have h := (transfers_iff_eq_padicTransfer ψ μ dt t hu hm f _).mpr rfl
  have e := (transfers_iff_difference _ _ _ _ hl m hu _).mp h z hz
  have he (i : Bool) : orbitValue (m z hz) f i = orbitValue ν f i := by
    rw [(hm z hz).orbitValue_eq hz f.continuous f.hasCompactSupport,
      hν.orbitValue_eq hz f.continuous f.hasCompactSupport]
  rw [e, orbitalDifference, orbitalDifference, he, he]

include hν in
/-- The regular Whittaker transfer with its central Tate epsilon and actual pairing weight. -/
theorem padicTransfer_eq_tateIntegral {K : Type} [Field K] [Algebra F.Carrier K]
    [IsSepClosure F.Carrier K] [IsAlgClosed K] (τ : Extension d →ₐ[F.Carrier] K) :
    padicTransfer d ψ μ dt t f z = normWeight d (t : F.Carrier) *
      (baseFactor vF Λ z * tateIntegral τ ν f hz hu) := by
  rw [tateIntegral_eq, padicTransfer_eq_difference μ dt ψ t f hz hu ν hν]

include hν in
theorem padicTransfer_lecture_tateIntegral {K : Type} [Field K] [Algebra F.Carrier K]
    [IsSepClosure F.Carrier K] [IsAlgClosed K] (τ : Extension d →ₐ[F.Carrier] K) :
    padicTransfer d ψ μ dt (Units.mk0 2 two_ne_zero) f z =
      lectureFactor vF Λ z * tateIntegral τ ν f hz hu := by
  rw [padicTransfer_eq_tateIntegral μ dt ψ _ f hz hu ν hν τ, lectureFactor_eq _ _ hl,
    Units.val_mk0, mul_assoc]

/-- Once the elliptic stable integrals have been fixed, prescribing both rational
integrals is equivalent to ordinary transfer and its two cover formulations. -/
theorem prescribesPadicOrbits_iff (hf : SameEllipticIntegrals μ f f₀) :
    PrescribesPadicOrbits μ dt ψ t f f₀ g ↔ AllPadicTransfers μ dt ψ t f g := by
  rw [allPadicTransfers_iff]
  constructor
  · intro hp
    obtain ⟨u, hu, m, hm, he⟩ := exists_padicTransfer ψ μ dt t
    apply (he f g).mp
    rw [transfers_iff_difference _ _ _ _ hl m hu _]
    intro z hz
    let K := AlgebraicClosure F.Carrier
    exact ((orbitFromTransfer_iff K hl hz hu (m z hz) f vF Λ t
      (padicLambda_ne_zero d ψ) _ (g z)).mp (hp K z hz u hu _ (hm z hz))).2
  · intro hg K _ _ _ _ z hz u hu ν hν
    apply (orbitFromTransfer_iff K hl hz hu ν f vF Λ t
      (padicLambda_ne_zero d ψ) _ _).mpr
    refine ⟨hf K d z hz u hu dt ν hν, ?_⟩
    rw [hg, padicTransfer_eq_difference μ dt ψ t f hz hu ν hν]

end OneTorus

variable {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) (ψ : ι → NontrivialAdditiveCharacter F)
  (t : ι → F.Carrierˣ) [Finite ι] [∀ i, (dt i).IsHaarMeasure]
  (hd : Pairwise fun i j => ¬ IsSquare (d i * d j))
  (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (g : ∀ i, SchwartzBruhat (Torus (d i)))

include hd in
theorem exists_prescribesPadicOrbits_iff :
    (∃ f, SameRegularStableIntegrals μ f f₀ ∧
      ∀ i, PrescribesPadicOrbits μ (dt i) (ψ i) (t i) f f₀ (g i)) ↔
    ∀ i z, g i z⁻¹ = g i z := by
  rw [← exists_padicTransfers_fixed_regular_iff μ d dt ψ t hd f₀ g]
  refine exists_congr fun f => and_congr_right fun hf => forall_congr' fun i => ?_
  exact prescribesPadicOrbits_iff μ (dt i) (ψ i) (t i) f f₀ (g i) hf.1

end Langlands.Endoscopy.EllipticSL2
