import Langlands.Covering.KazhdanPatterson.KPTameSphericalCharacter
import Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentProof
import Langlands.Covering.KazhdanPatterson.KPTraceIsotypic
import Langlands.Covering.KazhdanPatterson.KPRankTwoUnramifiedPlaceEquivariance
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots

/-! # Tame local models for the genuine discrete trace -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem cocycle_eq {G A : Type*} [Group G] [CommGroup A]
    {σ τ : CentralTwoCocycle G A} (h : ∀ x y, σ (x,y) = τ (x,y)) : σ = τ := by
  have he : σ.toFun = τ.toFun := funext fun p => h p.1 p.2
  cases σ
  cases τ
  cases he
  rfl

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
  (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

include hv in
private theorem exists_tameSplit : ∃ D : LocalSplitData (projection σ),
    IsKPNormalizedIntegralSplitData σ D (kpFinitePlace_natCast_ne_zero v) := by
  have he : σ = WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v c C.hc C.ρ :=
    cocycle_eq (kpFinitePlaceTwistedCocycle_apply hζ v c C.hc C.ρ)
  rw [he]
  exact ⟨_, WeilHilbertSymbol.isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData
    hζ v c C.hc C.ρ C.hJ C.s C.hs hv⟩

include hv in
/-- A normalized integral splitting of the twisted form at a tame place. -/
def tameSplit : LocalSplitData (projection σ) := (C.exists_tameSplit v hv).choose

local notation "D" => C.tameSplit v hv

theorem tameSplit_normalized :
    IsKPNormalizedIntegralSplitData σ D (kpFinitePlace_natCast_ne_zero v) :=
  (C.exists_tameSplit v hv).choose_spec

/-- Every genuine discrete summand has a local irreducible admissible model
whose integral fixed space, if nonzero, is a line. -/
theorem exists_tameTraceModel :
    letI := C.topology
    letI := (D).topology
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), IsFiniteMeasure ν →
    ∀ X, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (τ : Representation ℂ (σ).Extension V),
      IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ j X ∧
        (fixedVectors τ (D).lift.range ≠ ⊥ → Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1) := by
  let := C.topology
  have := C.group
  let := (D).topology
  intro ν hν hfin X hX
  obtain ⟨V, _, _, τ, ha, his, hi⟩ := kpDiscreteFiniteComponent K n hζ r c C.hc C.ρ C.J C.hJ
    C.s C.hs C.hcoeff C.hTor C.levels C.proj ν hν hfin v D (C.isHomeomorph_twisted v D) X hX.2
  refine ⟨V, inferInstance, inferInstance, τ, ha, hi, his, ?_⟩
  have hd (a b : Fin (r + 1) → Fvˣ) :
      σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  exact kpTameSphericalFixedLine (C.tameSplit_normalized v hv)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) hd (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property)
    τ ha hi (kpTraceIsotypic C v hX τ his hi).2

end KPTraceCoverData

end Langlands.KazhdanPatterson
