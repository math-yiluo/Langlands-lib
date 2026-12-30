import Langlands.Shimura.LevelHeckeDistribution
import Langlands.Covering.KazhdanPatterson.KPSectionFiniteTrace
import Langlands.Representation.Unramified.SphericalFixedLineProof

/-! # Spherical dimension from ordinary regular double cosets -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open BaseChange Correspondence GeneralLinear.BlockShape GeneralLinear.Iwasawa
open KazhdanPatterson Unramified
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

open Hecke.TestFunction _root_.MeasureTheory
open private finite_exponents from Langlands.Covering.KazhdanPatterson.KPFiniteCellProjection
open scoped Classical
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

section Normalization

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

local notation "G" => GeneralLinear (r+1) F
set_option quotPrecheck false in
local notation "I" => CompactOpenLevel.mk ((singletons (r+1)).leviCongruenceOpenSubgroup F)
  ((singletons (r+1)).isCompact_leviCongruenceOpenSubgroup F)

/-- Convert the coefficients of normalized regular cells to those of raw operators. -/
def rawRegularCellCoefficients (v : Fˣ) (a : StrictWeight (r+1) →₀ ℂ) : StrictWeight (r+1) →₀ ℂ :=
  Finsupp.onFinset a.support (fun d => a d *
    (kpWeylDiscriminantFactor (diagonalUnits (uniformizerDiagonal v d.val)) : ℂ)⁻¹)
    (fun _ h => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul h))

/-- On strict cells the Weyl factor is nonzero, so the conversion preserves support. -/
theorem rawRegularCellCoefficients_support {v : Fˣ} (hv : ValuativeRel.valuation F (v : F) < 1)
    (a : StrictWeight (r+1) →₀ ℂ) : (rawRegularCellCoefficients v a).support = a.support := by
  ext d
  have hmem : diagonalUnits (uniformizerDiagonal v d.val) ∈ kpRegularCell (uniformizerDiagonal v d.val) :=
    (mem_doubleCosetSet _ _ _).mpr ⟨1, one_mem _, 1, one_mem _, by simp⟩
  have hn := (kpWeylFactor_regular (kpRegularCell_regular (kpCell_strict hv d) hmem)).1
  simp [Finsupp.mem_support_iff, rawRegularCellCoefficients, hn]

/-- One normalized exponent sum is the raw level trace divided by the Weyl factor. -/
theorem regularCell_characterSum_eq_trace {v : Fˣ} (hv : ValuativeRel.valuation F (v : F) < 1)
    (π : Representation ℂ G V) (hπ : IsAdmissible π) (d : StrictWeight (r+1)) :
    kpCellCharacterSum (kpCellExponents hv π hπ) d =
      (kpWeylDiscriminantFactor (diagonalUnits (uniformizerDiagonal v d.val)) : ℂ)⁻¹ *
        LinearMap.trace ℂ _ (LevelHecke.heckeOperator π I I
          (diagonalUnits (uniformizerDiagonal v d.val))) := by
  let _ : MeasurableSpace G := borel _
  let _ : BorelSpace G := ⟨rfl⟩
  let μ := RankinSelberg.normalizedCompactOpenHaar (I).openSubgroup (I).isCompact
  have hm : (μ.real ((I).openSubgroup : Set G) : ℂ) = 1 := by
    simp [μ, Measure.real, RankinSelberg.normalizedCompactOpenHaar_self]
  have h := kpRegularCell_expansion μ hv π hπ d
  rw [kpRegularCellTest, map_smul, smul_eq_mul,
    LevelHecke.distribution_doubleCosetIndicator_eq_trace_heckeOperator μ π hπ I,
    hm, one_mul, one_mul] at h
  exact h.symm

end Normalization

variable {q : ℕ} [Fact q.Prime] (L : PadicField.{0} q) {r : ℕ}

/-- Spherical dimension is one at every present spectrum and zero at the absent one. -/
theorem sphericalDimension_eq_cellSpectrum (π : AutomorphicObject.{0,0} L r.succPNat) :
    (Module.finrank ℂ (fixedVectors π.obj.representation (sphericalOpenSubgroup L r).toSubgroup) : ℂ) =
      (kpCellLinearSpectrum L π).elim 0 (fun _ => 1) := by
  rw [sphericalOpenSubgroup_toSubgroup]
  cases ht : kpCellLinearSpectrum L π with
  | none =>
    have hz : fixedVectors π.obj.representation (sphericalSubgroup L r) = ⊥ := by
      by_contra h
      obtain ⟨s, hs⟩ := sphericalSpectrumExistence q L r π h
      have he := (kpCellLinearSpectrum_eq_some L π s).mpr hs
      rw [ht] at he
      contradiction
    rw [hz]
    simp
  | some t =>
    obtain ⟨_, _, hs, _⟩ := (kpCellLinearSpectrum_eq_some L π t).mp ht
    rw [sphericalFixedLine q L r π hs]
    simp

set_option maxHeartbeats 1000000 in
/-- Interpolate an arbitrary function of the spherical spectrum, extended by
zero on nonspherical competitors, by ordinary double-coset traces. -/
theorem exists_regularCellTrace_of_spectrum (v : L.Carrierˣ) (hv : FML.ord L.Carrier (v : L.Carrier) = 1)
    (S : Set (AutomorphicObject.{0,0} L r.succPNat)) (hS : S.Finite)
    (b : Option (Eigenvalues (r+1)) → ℂ) (hb : b none = 0) :
    let I := CompactOpenLevel.mk ((singletons (r+1)).leviCongruenceOpenSubgroup L.Carrier)
      ((singletons (r+1)).isCompact_leviCongruenceOpenSubgroup L.Carrier)
    ∃ a : StrictWeight (r+1) →₀ ℂ, ∀ π ∈ S,
      b (kpCellLinearSpectrum L π) =
        ∑ d ∈ a.support, a d * LinearMap.trace ℂ _ (LevelHecke.heckeOperator
          (G := GeneralLinear (r+1) L.Carrier) π.obj.representation I I
          (diagonalUnits (uniformizerDiagonal v d.val))) := by
  intro I
  have hv' := (GeneralLinear.PositiveSpherical.isUniformizingElement_of_ord_eq_one hv).1
  have hord : L.canonicalTopologicalData.ord (v : L.Carrier) = 1 :=
    WithTop.coe_injective ((FML.Padic.ord_eq_host_ord_of_ne_zero L.canonicalTopologicalData
      v.ne_zero).symm.trans hv)
  let m := fun π : AutomorphicObject.{0,0} L r.succPNat =>
    kpCellExponents (r := r) (ϖ := v) hv' π.obj.representation π.property.2
  obtain ⟨a, ha⟩ := exists_kpSectionInterpolation (finite_exponents hS m) b hb
  refine ⟨rawRegularCellCoefficients v a, ?_⟩
  intro π hπ
  have he := ha (m π) (fun _ hx => Set.mem_biUnion hπ hx) (kpCellLinearSpectrum L π) (by
    intro z ho
    simp only [kpCellLinearSpectrum_eq_some, kpCellProjection, m,
      kpCellExponents_count_opposite L π hv' hord ho]
    split
    · exact div_self (Nat.cast_ne_zero.mpr (kpWeylCount_ne_zero _))
    · simp)
  rw [← he, rawRegularCellCoefficients_support hv']
  refine Finset.sum_congr rfl ?_
  intro d _
  dsimp only [m, rawRegularCellCoefficients, Finsupp.onFinset_apply]
  rw [mul_assoc]
  exact congrArg (fun x : ℂ => a d * x)
    (regularCell_characterSum_eq_trace (r := r) (v := v) hv' π.obj.representation π.property.2 d)

/-- One finite expansion of spherical dimension on a given finite set of irreducibles. -/
theorem exists_regularCellTrace (v : L.Carrierˣ) (hv : FML.ord L.Carrier (v : L.Carrier) = 1)
    (S : Set (AutomorphicObject.{0,0} L r.succPNat)) (hS : S.Finite) :
    let I := CompactOpenLevel.mk ((singletons (r+1)).leviCongruenceOpenSubgroup L.Carrier)
      ((singletons (r+1)).isCompact_leviCongruenceOpenSubgroup L.Carrier)
    ∃ a : StrictWeight (r+1) →₀ ℂ, ∀ π ∈ S,
      (Module.finrank ℂ (fixedVectors π.obj.representation (sphericalOpenSubgroup L r).toSubgroup) : ℂ) =
        ∑ d ∈ a.support, a d * LinearMap.trace ℂ _ (LevelHecke.heckeOperator
          (G := GeneralLinear (r+1) L.Carrier) π.obj.representation I I
          (diagonalUnits (uniformizerDiagonal v d.val))) := by
  intro I
  obtain ⟨a, ha⟩ := exists_regularCellTrace_of_spectrum L v hv S hS (fun t => t.elim 0 (fun _ => 1)) rfl
  exact ⟨a, fun π hπ => (sphericalDimension_eq_cellSpectrum L π).trans (ha π hπ)⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
