import Langlands.Covering.KazhdanPatterson.KPInterpolatedCellTest
import Langlands.Representation.Exponents.WeylBranchPiecesSubquotient
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Cell projection at an irreducible ordinary principal series -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open BaseChange BaseChange.WeylJacquet Correspondence Unramified Unramified.SphericalExistence
open scoped Classical
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

private theorem equiv_of_embedding {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G V} {ρ : Representation ℂ G W}
    (hπ : π.IsIrreducible) (hρ : ρ.IsIrreducible) (j : π.IntertwiningMap ρ)
    (hj : Function.Injective j) : Nonempty (π.Equiv ρ) := by
  have : π.IsIrreducible := hπ
  have : ρ.IsIrreducible := hρ
  have : Nontrivial V := CuspidalSupport.nontrivial_of_isIrreducible π
  have hj0 : j ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact hx (hj (show j x = j 0 by rw [h]; rfl))
  exact ⟨j.ofBijective ⟨hj, (Representation.IsIrreducible.surjective_or_eq_zero j).resolve_right hj0⟩⟩

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {r : ℕ}
  (A : AutomorphicObject.{0,0} E r.succPNat) {z : Fin (r+1) → ℂˣ}

/-- At an irreducible principal series, membership of the given ordered
exponent in the Jacquet multiset already determines the unordered spectrum. -/
theorem kpBorelWeight_iff_spectrum (hi : (principalSeriesOfTuple E z).IsIrreducible) :
    z ∈ borelJacquetMultiset E (r := r) A.obj.representation ↔
      HasSphericalSpectrum E A (Eigenvalues.ofTuple z) := by
  obtain ⟨B, hB⟩ := sphericalConstituentExistence p E r z
  obtain ⟨g⟩ := CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient
    hi B.property.1 hB.2
  constructor
  · intro hz
    obtain ⟨j, hj⟩ := exists_embedding_of_borelJacquet_weight E A hz
    obtain ⟨f⟩ := equiv_of_embedding A.property.1 hi j hj
    exact ⟨z, rfl, (isSphericalConstituent_iff_of_equiv E z (f.trans g)).mpr hB⟩
  · rintro ⟨a, ha, hA⟩
    obtain ⟨f⟩ := sphericalConstituentUniqueness p E r a z ha A B hA hB
    rw [borelJacquetMultiset_eq_of_equiv E A.property.2 (f.trans g.symm),
      principalSeries_borelJacquetMultiset]
    exact Multiset.count_ne_zero.mp (kpWeylCount_ne_zero z)

theorem kpBorelCount_irreducible (hi : (principalSeriesOfTuple E z).IsIrreducible) :
    kpCellProjection z (borelJacquetMultiset E (r := r) A.obj.representation) =
      if HasSphericalSpectrum E A (Eigenvalues.ofTuple z) then 1 else 0 := by
  split
  · next hs =>
      obtain ⟨a, ha, hA⟩ := hs
      obtain ⟨B, hB⟩ := sphericalConstituentExistence p E r z
      obtain ⟨f⟩ := sphericalConstituentUniqueness p E r a z ha A B hA hB
      obtain ⟨g⟩ := CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient hi B.property.1 hB.2
      rw [borelJacquetMultiset_eq_of_equiv E A.property.2 (f.trans g.symm),
        principalSeries_borelJacquetMultiset]
      exact div_self (Nat.cast_ne_zero.mpr (kpWeylCount_ne_zero z))
  · next hs =>
      rw [kpCellProjection, Multiset.count_eq_zero.mpr (mt (kpBorelWeight_iff_spectrum E A hi).mp hs),
        Nat.cast_zero, zero_div]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (e : E.Carrier ≃+* F) (he : Continuous e) (he' : Continuous e.symm) {ϖ : Fˣ}

set_option maxHeartbeats 1000000 in
/-- Transport the projection to the completion without reordering the tuple. -/
theorem kpCellProjection_linear_irreducible
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (r+1) F) V) (hπ : IsAdmissible π)
    (f : Representation.Equiv (A.obj.representation.comp
      (GeneralLinear.fieldEquiv (r+1) e.symm he' he).toMonoidHom) π)
    (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) (hord : FML.ord F (ϖ : F) = 1)
    (hi : (kpTupleLinearSeries E e z).IsIrreducible) :
    kpCellProjection z (kpCellExponents hϖ π hπ) =
      if HasSphericalSpectrum E A (Eigenvalues.ofTuple z) then 1 else 0 := by
  let u := Units.map e.symm.toMonoidHom ϖ
  have hϖ' : ValuativeRel.valuation E.Carrier (u : E.Carrier) < 1 :=
    (LocalField.valuation_lt_one_map_iff e.symm he' he (ϖ : F)).2 hϖ
  have hOrd : E.canonicalTopologicalData.ord (u : E.Carrier) = 1 := by
    have h := (LocalField.ord_map e.symm he' he (ϖ : F)).trans hord
    have hm := FML.Padic.ord_eq_host_ord_of_ne_zero E.canonicalTopologicalData
      ((map_ne_zero e.symm).mpr ϖ.ne_zero)
    exact WithTop.coe_injective (hm.symm.trans h)
  rw [← kpCellExponents_transport (r := r) (ϖ := ϖ) e.symm he' he hord hϖ hϖ' A.obj.representation π A.property.2 hπ f,
    kpCellExponents_eq_borelJacquetMultiset (r := r) (ϖ := u) E A.obj.representation A.property.2 hϖ' hOrd]
  exact kpBorelCount_irreducible E A ((isIrreducible_comp_continuousMulEquiv_iff
    (principalSeriesOfTuple E z) (GeneralLinear.fieldEquiv (r+1) e.symm he' he)).mp hi)

/-- The ordinary competitor in the field coordinates of the matched test. -/
def kpCellOrdinaryModel := A.obj.representation.comp (GeneralLinear.fieldEquiv (r+1) e.symm he' he).toMonoidHom

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
theorem kpCellOrdinaryModel_admissible : IsAdmissible (kpCellOrdinaryModel E A e he he') :=
  isAdmissible_comp_continuousMulEquiv _ (GeneralLinear.fieldEquiv (r+1) e.symm he' he) A.property.2

open _root_.MeasureTheory GeneralLinear.BlockShape
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
local notation "G" => GeneralLinear (r+1) F
set_option quotPrecheck false in
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup F

set_option maxHeartbeats 1000000 in
/-- The interpolated ordinary trace on the transported competitor, with its Haar factor. -/
theorem IsKPCellInterpolation.spectrum_trace
    {s : Set (Fin (r+1) → ℂˣ)} {a : StrictWeight (r+1) →₀ ℂ} (ha : IsKPCellInterpolation s z a)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (hϖ : ValuativeRel.valuation F (ϖ : F) < 1) (hord : FML.ord F (ϖ : F) = 1)
    (hi : (kpTupleLinearSeries E e z).IsIrreducible)
    (hm : ∀ x ∈ kpCellExponents hϖ (kpCellOrdinaryModel E A e he he')
      (kpCellOrdinaryModel_admissible E A e he he'), x ∈ s) :
    Character.distribution μ (kpCellOrdinaryModel E A e he he')
      (kpCellOrdinaryModel_admissible E A e he he') (kpInterpolatedCellTest ϖ a) =
      if HasSphericalSpectrum E A (Eigenvalues.ofTuple z) then (μ.real (I : Set G) : ℂ) else 0 := by
  rw [ha.linear_trace μ hϖ _ _ hm, kpCellProjection_linear_irreducible E A e he he'
    (kpCellOrdinaryModel E A e he he') _ (Representation.Equiv.refl _) hϖ hord hi]
  split <;> simp

end Langlands.KazhdanPatterson
