import Langlands.Covering.KazhdanPatterson.KPTupleLinearCharacter
import Langlands.Covering.KazhdanPatterson.KPTupleRootSum
import Langlands.Covering.KazhdanPatterson.KPTameSeriesTransfer

/-! # Character transfer for the tame tuple and its cuspidal parameter -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n k : ℕ}

open Langlands.Unramified PadicField.TopologicalData
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

/-- The ordinary character formula along a single power fibre, extended by zero. -/
def KPTupleRootClasses.linearValue {a : GeneralLinear r F} (C : KPTupleRootClasses n k a)
    (χ : Fin r → Fˣ →* ℂˣ) (x : GeneralLinear r F) : ℂ := by
  classical
  exact if h : x ^ n = a then kpTupleLeviSum χ (C.d ⟨x, h⟩) 1 else 0

variable [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (K : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hK : ∀ t u : Fin (r+1) → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)

local notation "σ" => K.pointwiseMul (determinantTwist (r := r+1) H c)

variable {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist (r := r+1) H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {P : KPPrincipalSeriesCharacter (K.pointwiseMul (determinantTwist (r := r+1) H c)) D ε}
  {p : ℕ} [Fact p.Prime] {E : PadicField.{0} p}
  {e : E.Carrier ≃+* F} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ a b : Fin (r+1) → Fˣ,
    (K.pointwiseMul (determinantTwist (r := r+1) H c)) (diagonalUnits a, diagonalUnits b) = torusPairing H c a b}
  {z : Fin (r+1) → ℂˣ}

include hH hK in
/-- At tame degree and with coprime center degree, the two irreducible series
attached to the tuple satisfy the character lift identity. -/
theorem IsKPTameTupleSeries.characterLift (hP : IsKPTameTupleSeries E e σ D H c hA hσ ε z P)
    (he : Continuous e) (he' : Continuous e.symm)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hcop : Int.gcd (n : ℤ) (((r+1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)
    (hi : (kpTupleLinearSeries E e z).IsIrreducible) :
    letI := D.topology
    (P.principalSeries hn).obj.IsIrreducible →
    IsKPCharacterLift hn K H c D ε (P.principalSeries hn).obj.representation
      (kpTupleLinearSeries E e z) := by
  classical
  let := D.topology
  intro ht
  refine ⟨ht, (P.principalSeries hn).property, hi, P.isAdmissible_principalSeries hn,
    kpTupleLinearSeries_admissible E e he he' z, ?_⟩
  intro x hx
  obtain ⟨m, ⟨C⟩⟩ := exists_kpTupleRootClasses n hx
  let s : {t : GeneralLinear (r+1) F // t ^ n = x ^ n} := ⟨x, rfl⟩
  let χ := fun i => kpTransportCharacter E e (z i)
  have hb (u : {t : GeneralLinear (r+1) F // t ^ n = x ^ n}) :
      C.linearValue χ u.val = kpTupleLeviSum χ (C.d u) 1 := by
    rw [KPTupleRootClasses.linearValue, dite_eq_left u.property]
  refine ⟨_, C.linearValue χ, hP.inducedStar hn hζ K H c hH hK hcop x hx (C.d s)
    (C.powers s) C.g (C.conj s), ?_, ?_⟩
  · intro t h
    rw [hb ⟨t, h⟩]
    exact kpTupleLinearSeries_character E e he he' z t ((InducedLift.power_fibre (n := n) hx).2 t h)
      (C.d ⟨t, h⟩) (C.classes ⟨t, h⟩)
  · exact C.lift_sum hn hζ K H c hH hK hx s ε hn1 hcop χ
      (fun i => kpTransportCharacter_eq_of_pow_eq E e (z i)) _ hb

end Langlands.KazhdanPatterson

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open CompletionPadic PadicField.TopologicalData

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
  (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "D" => C.tameSplit v hv
local notation "Ev" => CompletionPadic.padicField v
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v

/-- The principal series pairs constructed at tame finite places transfer. -/
theorem tameSeriesTransfer
    (hgcd : Int.gcd (n : ℤ) (((r + 1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)
    (he : Continuous (e v) ∧ Continuous (e v).symm) : C.TameSeriesTransfer v hv e := by
  let := (D).topology
  intro z P _ hp
  have he₁ : @Continuous _ _ (Ev).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace Fv)) (e v) := by
    rw [← completion_topology_eq v]
    exact he.1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace Fv))
      (Ev).canonicalTopologicalData.topology (e v).symm := by
    rw [← completion_topology_eq v]
    exact he.2
  exact IsKPTameTupleSeries.characterLift (P := P) (E := Ev) (e := e v) (z := z)
    hn (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ) Hv c (Or.inr rfl)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ 0 C.hc C.ρ C.hcoeff v)
    hp.2.1 he₁ he₂ (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) hgcd hp.1 hp.2.2.1

variable [CompactSpace (AdeleQuotient K)]

/-- The actual cuspidal component has a spherical character lift with the
prescribed parameter at every tame place outside the exceptional set. -/
theorem hasTameLiftParameter_cuspidal
    (hgcd : Int.gcd (n : ℤ) (((r + 1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1)
    {V : Finset (Global.FinitePlace K)} (i : KPSphericalCuspidalFamily n r e V)
    (w : {u // u ∉ V})
    (hw : (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (he : Continuous (e w.val) ∧ Continuous (e w.val).symm) :
    letI := (C.tameSplit w.val hw).topology
    letI : MeasurableSpace (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension := borel _
    ∀ (μ : Measure (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension) [μ.IsHaarMeasure]
      (ϖ : (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
      IsUniformizingElement (ValuativeRel.valuation _) ϖ →
      C.HasTameLiftParameter w.val hw e μ ϖ i.val.1 (i.parameters w) := by
  exact C.hasTameLiftParameter_of_seriesTransfer e hgcd i w hw he
    (C.tameSeriesTransfer w.val hw e hgcd he)

end Langlands.KazhdanPatterson.KPTraceCoverData
