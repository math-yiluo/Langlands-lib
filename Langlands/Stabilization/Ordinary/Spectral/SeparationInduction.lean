import Langlands.Stabilization.Ordinary.Spectral.MultiplierTransport
import Langlands.Stabilization.Ordinary.Spectral.OrbitalIdentity

/-! Rank induction for the auxiliary kernel conditions in separation. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000

open scoped Classical
open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers Multiplier DiscreteDomain

universe w u v z
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  {P : Parameters.{w,u,v} A} (R : P.Radii) {i : ι}
  {L : (A.site i).data.Level} {f : L.Tests} {t : ℝ}

namespace Radii

/-- The analytic step on the proper auxiliary models. The kernel bounds
allowed as inputs involve distributions strictly below the target rank. -/
def AuxiliaryStep (B : ∀ i, A.Auxiliary i) : Prop :=
  ∀ i c j, P.NullThrough (A.rank (A.next i c)) → ∀ s, 0 ≤ s →
    R.Vanishes (A.link i c).target_quasi s ((B i).model c j)

namespace AuxiliaryStep

variable {R} {B : ∀ i, A.Auxiliary i} (H : R.AuxiliaryStep B)

include H in
theorem nullThrough (n : ℕ) : P.NullThrough n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi s hs K p ω
    have hv : (B i).Vanishes R s := by
      intro c j
      have hd := lt_of_lt_of_le (A.decrease i c) hi
      exact H i c j (ih _ hd) _ (add_nonneg hs (A.link i c).shift.coe_nonneg)
    exact hv.sliceNull hs p ω

include H in
theorem auxiliary (i : ι) (s : ℝ) (hs : 0 ≤ s) : (B i).Vanishes R s :=
  fun c j => H i c j (H.nullThrough _) _ (add_nonneg hs (A.link i c).shift.coe_nonneg)

include H in
theorem lowerNull (i : ι) (s : ℝ) (hs : 0 ≤ s) : A.LowerNull i s :=
  (H.auxiliary i s hs).lowerNull hs

section Separation

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group W] [Fintype W] {ρ : W →* V ≃ₗᵢ[ℝ] V}
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (Z : Representatives ρ (P.Ω i)) {r k : ℝ} {size : ∀ j, P.Ω j → ℝ}
  {u : (V → ℂ) → L.Tests}

include H in
theorem difference_zero (hr : 0 ≤ r) (hk : 0 < k) (hs : P.Supported size i r (extend L f))
    (hz : ∀ κ, ‖Complex.reCLM.comp (Z.z κ)‖ ≤ size i κ)
    (hu : Transports Z L f u)
    (he : LeviEstimate ρ r k t fun s g => A.differenceAt i s L (u g))
    (ν : P.Ω i) (hν : R.height i ν = t) : P.differenceSliceAt i t L f ν = 0 :=
  differenceSliceAt_zero R Z hr hk hs hz (hu.actsOn (H.nullThrough _)) he ν hν

include H in
theorem stable_zero (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (hr : 0 ≤ r) (hk : 0 < k) (hs : P.Supported size i r (extend L f))
    (hz : ∀ κ, ‖Complex.reCLM.comp (Z.z κ)‖ ≤ size i κ)
    (hu : Transports Z L f u)
    (he : LeviEstimate ρ r k t fun s g => A.stableAt i hq s L (u g))
    (ν : P.Ω i) (hν : R.height i ν = t) : P.stableSliceAt i hq t L f ν = 0 :=
  stableSliceAt_zero R Z hq hr hk hs hz (hu.actsOn (H.nullThrough _)) he ν hν

end Separation

variable (ht : 0 ≤ t) (M : (A.site i).S.G.toMultipleGroup.IsQuasiSplit → Model L)
  (hM : ∀ hq, P.NullThrough (A.rank i) → R.Vanishes hq t (M hq))

def levels : R.StableLevels t L where
  auxiliary := B i
  lower := H.auxiliary i t ht
  source := M
  principal hq := hM hq (H.nullThrough _)

variable (f : L.Tests) (m : ∀ c, (A.link i c).Matching (extend L f))
  (hp : (A.site i).S.G.toMultipleGroup.IsQuasiSplit → (A.site i).S.IsEllipticRelevant (A.site i).S.principal)
  (hi : ∀ c, IsSelf (A.site i).S c → (A.site i).S.iota c = 1)
  (hd : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit → P.NullThrough (A.rank i) →
    ∀ ν, R.height i ν = t → P.differenceSliceAt i t L f ν = 0)

include hp hi hd in
theorem weighted_slice {Λ : Type z} (p : P.Ω i → Λ) (ω : Λ) :
    HasSum (fun d => ((A.site i).S.iota d : ℂ) * (H.levels ht M hM).sliceValue ht f m p ω d)
      (P.traceSlice i p ω t (extend L f)) :=
  (H.levels ht M hM).hasSum_traceSlice ht f m hp hi (fun hn => hd hn (H.nullThrough _)) p ω

include hp hi hd in
theorem weighted :
    HasSum (fun d => ((A.site i).S.iota d : ℂ) * (H.levels ht M hM).value ht f m d)
      (discreteAt (A.site i).data L t f) :=
  (H.levels ht M hM).hasSum_discreteAt ht f m hp hi (fun hn => hd hn (H.nullThrough _))

end AuxiliaryStep
end Radii
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
