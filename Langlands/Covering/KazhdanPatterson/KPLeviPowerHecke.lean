import Langlands.Covering.KazhdanPatterson.KPLeviFinitePowerProduct
import Langlands.Covering.KazhdanPatterson.KPLeviFiniteCompressions
import Langlands.Covering.KazhdanPatterson.KPLeviFinitePartParameter

/-! # The Levi parameter from local Hecke bounds on determinant-power subgroups -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 50000

namespace Langlands.KazhdanPatterson
open Global GeneralLinear NumberField IsDedekindDomain KTheory Langlands.Analysis
open Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity Langlands.Unramified
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {M E : Type} [Group M] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}

namespace KPTraceCoverData
variable (C : KPTraceCoverData hζ (r+1) c)

/-- Local compression bounds for the pullback to the restricted product
of determinant-power groups, retaining the central kernels at infinity. -/
def HasPowerHeckeBounds [CompleteSpace E] (ρ : Representation ℂ M E) (hn : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (j : C.idelePower →* M) : Prop :=
  letI := C.topology
  HasLocalHeckeBounds C.localFinitePowerLevel (boundedAction
    (ρ.comp ((j.comp C.finiteIdelePower.subtype).comp C.finitePowerMap)) (fun _ x => hn _ x))

theorem finitePart_of_powerHecke [CompleteSpace E] [Nontrivial E] {ρ : Representation ℂ M E}
    (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) (j : C.idelePower →* M)
    (hc : letI := C.topology
          letI := C.datum.adelicTopology
          ∀ x, Continuous fun g => ρ (j g) x)
    (hf : C.HasPowerHeckeBounds ρ hn j) : C.HasFinitePartCoefficients ρ j := by
  let := C.topology
  let := C.datum.adelicTopology
  let σ := ρ.comp (j.comp C.finiteIdelePower.subtype)
  obtain ⟨x,hx,h⟩ := HasLocalHeckeBounds.exists_finite C.localFinitePowerLevel
    (σ.comp C.finitePowerMap) (fun _ y => hn _ y)
    (fun y => (hc y).comp C.continuous_finitePowerMap.subtype_val) hf
  exact ⟨x,hx,HasFiniteCyclicCoefficients.of_surjective (ρ := σ) C.finitePowerMap
    C.finitePowerMap_surjective h⟩

namespace LeviSummand
variable {C} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
variable {Q : C.LeviQuotientData (kpLeviShape l hs)} (S : C.LeviSummand (kpLeviShape l hs) Q)
  (Y : ∀ i : Fin k, KPTraceCoverData hζ (l i + 1) c)

/-- Require the local bounds only in blocks of size at least two. -/
def HasBlockHeckeBounds : Prop :=
  letI := S.completeSpace
  ∀ i, 0 < l i → (Y i).HasPowerHeckeBounds S.action S.norm_action
    ((C.powerBlockInclusion (kpLeviShape l hs) i).comp
      (C.idelePowerBlockEquiv (kpLeviShape l hs) Y (Nat.succ_pos r) i).toMonoidHom)

theorem finitePlaces_of_blockHecke (hf : S.HasBlockHeckeBounds Y) :
    S.HasFinitePlaceCoefficients Y := by
  have := S.completeSpace
  have := S.nontrivial
  intro i hi
  refine (Y i).finitePart_of_powerHecke (ρ := S.action) S.norm_action _ ?_ (hf i hi)
  let := C.topology
  let := (Y i).topology
  let := C.datum.adelicTopology
  let := (Y i).datum.adelicTopology
  intro x
  exact (S.continuous_action x).comp (C.continuous_powerInclusion_equiv (kpLeviShape l hs) Y i)

end LeviSummand
end KPTraceCoverData

/-- The inducing summand gives a Levi parameter under the local compression bounds. -/
theorem KPLeviParameter.of_blockHecke [CompactSpace (AdeleQuotient K)]
    {C : KPTraceCoverData hζ (r+1) c} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
    {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (Q : C.LeviQuotientData (kpLeviShape l hs))
    (S : C.LeviSummand (kpLeviShape l hs) Q) (hl : S.Induces V u)
    (Y : ∀ i : Fin k, KPTraceCoverData hζ (l i + 1) c) (hf : S.HasBlockHeckeBounds Y) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u :=
  .of_finitePlaces h1 hk e he Q S hl Y (S.finitePlaces_of_blockHecke Y hf)

end Langlands.KazhdanPatterson
