import Langlands.Covering.KazhdanPatterson.KPTupleLinearCharacter
import Langlands.Covering.KazhdanPatterson.KPCellTransport
import Langlands.Covering.KazhdanPatterson.KPCoveredCellParameter
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTransport
import Langlands.Covering.KazhdanPatterson.KPSphericalCellCount

/-! # Normalized multiplicities detecting a tame lift fibre -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange BaseChange.WeylJacquet
open NormalizedTwoCocycle.Extension (projection)
open KTheory CharZeroLocalField Langlands.Unramified PadicField.TopologicalData Correspondence Unramified.SphericalExistence
open scoped Classical
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (e : E.Carrier ≃+* F) (he : Continuous e) (he' : Continuous e.symm)
  {r : ℕ} {ϖ : Fˣ}

/-- Multiplicity divided by the order of the stabilizer of the tuple. -/
def kpCellProjection {k : ℕ} (z : Fin k → ℂˣ) (m : Multiset (Fin k → ℂˣ)) : ℂ :=
  (m.count z : ℂ) / kpWeylCount z

private theorem projectedCount {k : ℕ} (z : Fin k → ℂˣ) (m : Multiset (Fin k → ℂˣ))
    (P : Prop) (h : m.count z = if P then kpWeylCount z else 0) :
    kpCellProjection z m = if P then 1 else 0 := by
  rw [kpCellProjection, h]
  split
  · exact div_self (Nat.cast_ne_zero.mpr (kpWeylCount_ne_zero z))
  · simp

include he he' in
private theorem mappedOrder (hord : FML.ord F (ϖ : F) = 1) :
    E.canonicalTopologicalData.ord (Units.map e.symm.toMonoidHom ϖ : E.Carrierˣ) = 1 := by
  have h := (LocalField.ord_map e.symm he' he (ϖ : F)).trans hord
  have hm := FML.Padic.ord_eq_host_ord_of_ne_zero E.canonicalTopologicalData
    ((map_ne_zero e.symm).mpr ϖ.ne_zero)
  exact WithTop.coe_injective (hm.symm.trans h)

set_option maxHeartbeats 1000000 in
/-- The transported ordinary tuple series has the full Weyl multiset. -/
theorem kpTupleLinearSeries_cellExponents (z : Fin (r+1) → ℂˣ)
    (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) (hord : FML.ord F (ϖ : F) = 1) :
    kpCellExponents hϖ (kpTupleLinearSeries E e z) (kpTupleLinearSeries_admissible E e he he' z) =
      weylTupleMultiset z := by
  let u := Units.map e.symm.toMonoidHom ϖ
  have hϖ' : ValuativeRel.valuation E.Carrier (u : E.Carrier) < 1 := (LocalField.valuation_lt_one_map_iff e.symm he' he (ϖ : F)).2 hϖ
  exact (kpCellExponents_transport (r := r) (ϖ := ϖ) e.symm he' he hord hϖ hϖ' (principalSeriesOfTuple E z)
    (kpTupleLinearSeries E e z) (principalSeriesOfTuple_isAdmissible E z)
    (kpTupleLinearSeries_admissible E e he he' z) (Representation.Equiv.refl (kpTupleLinearSeries E e z))).symm.trans
      ((kpCellExponents_eq_borelJacquetMultiset (r := r) (ϖ := u) E (principalSeriesOfTuple E z) (principalSeriesOfTuple_isAdmissible E z) hϖ' (mappedOrder (ϖ := ϖ) E e he he' hord)).trans
        (principalSeries_borelJacquetMultiset E z))

set_option maxHeartbeats 1000000 in
/-- In any field model the opposite tuple projects onto its spherical spectrum. -/
theorem kpCellProjection_linear (A : AutomorphicObject.{0,0} E r.succPNat)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (r+1) F) V) (hπ : IsAdmissible π)
    (f : Representation.Equiv (A.obj.representation.comp
      (GeneralLinear.fieldEquiv (r+1) e.symm he' he).toMonoidHom) π)
    (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) (hord : FML.ord F (ϖ : F) = 1)
    {z : Fin (r+1) → ℂˣ} (ho : IsOppositeWeightOrder z) :
    kpCellProjection z (kpCellExponents hϖ π hπ) =
      if HasSphericalSpectrum E A (Eigenvalues.ofTuple z) then 1 else 0 := by
  let u := Units.map e.symm.toMonoidHom ϖ
  have hϖ' : ValuativeRel.valuation E.Carrier (u : E.Carrier) < 1 := (LocalField.valuation_lt_one_map_iff e.symm he' he (ϖ : F)).2 hϖ
  rw [← kpCellExponents_transport (r := r) (ϖ := ϖ) e.symm he' he hord hϖ hϖ' A.obj.representation π A.property.2 hπ f]
  exact projectedCount _ _ _ (kpCellExponents_count_opposite (r := r) (ϖ := u) E A hϖ' (mappedOrder (ϖ := ϖ) E e he he' hord) ho)

variable [CharZero F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  {c : ℤ}
  {hc : (typeASteinbergProjection (r+1) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r+1) F)}
  {ψ : (typeASteinbergProjection (r+1) F).ker →* rootsOfUnity n F}
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

local notation "G" => GeneralLinear (r + 1) F
set_option quotPrecheck false in
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup F
local notation "K" => steinbergKPCocycle hc ψ n hn hA H 0

include he he' hH hψ in
set_option maxHeartbeats 2500000 in
/-- For a tuple with an irreducible genuine tame model lifting to its linear
series, normalized multiplicity detects precisely the character-lift fibre. -/
theorem kpCellProjection_covered [Fintype (rootsOfUnity n F)] (hr : 1 < r+1)
    (h1 : KPMezoAssumptionOne n (r+1) c) (ho : Odd n)
    (hnp : n.Coprime (residueChar F)) (ha : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) (hord : FML.ord F (ϖ : F) = 1)
    (hgcd : Int.gcd (n : ℤ) (((r+1 : ℕ) : ℤ) * (1 + 2 * c) - 1) = 1) :
    let κ := K
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (_ : IsKPNormalizedIntegralSplitData σ D hn)
      (hI : (I).toSubgroup ≤ D.base.toSubgroup)
      (hσ : ∀ t u : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (z : Fin (r+1) → ℂˣ)
      (Q : KPPrincipalSeriesCharacter σ D ε), IsKPTameTupleSeries E e σ D H c hA hσ ε z Q →
    letI := D.topology
    (Q.principalSeries hn).obj.IsIrreducible →
    IsKPCharacterLift hn κ H c D ε (Q.principalSeries hn).obj.representation (kpTupleLinearSeries E e z) →
    ∀ (X : KPGenuineSmoothRep.{0,0} σ D.topology ε) (hX : X.obj.IsAdmissible), X.obj.IsIrreducible →
    kpCellProjection z (kpCoveredCellExponents σ D hn ho hI hnp hϖ X.obj.representation hX) =
      if IsKPCharacterLift hn κ H c D ε X.obj.representation (kpTupleLinearSeries E e z) then 1 else 0 := by
  intro κ σ D hD hI hσ ε z Q hQ
  let := D.topology
  intro hiQ hlQ X hX hi
  apply projectedCount
  split
  · next hl =>
      rw [IsKPCharacterLift.cellExponents hζ hH hψ hr h1 ho hnp ha hϖ D hI ε hl hX
        (kpTupleLinearSeries_admissible E e he he' z), kpTupleLinearSeries_cellExponents E e he he' z hϖ hord]
      rfl
  · next hl =>
      apply Multiset.count_eq_zero.mpr
      intro hz
      obtain ⟨f⟩ := kpCoveredCellEquiv σ D hn H c hA hσ E e he he' hD ho hI hnp hϖ hord hgcd Q hQ X hiQ hX hi hz
      exact hl (hlQ.of_equiv_left f.symm)

end Langlands.KazhdanPatterson
