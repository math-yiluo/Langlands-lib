import Langlands.Covering.KazhdanPatterson.CoverCasselmanVolume
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesGeometry
import Langlands.Covering.KazhdanPatterson.LocalSplitCompactness
import Langlands.Group.GL.PrincipalLevelDominance
import Langlands.Representation.Exponents.HaarNormalizedLatticeCoefficientBoundProof
import Langlands.Representation.MatrixCoefficient.CompactTranslateLatticeBoundProof
import Langlands.Representation.MatrixCoefficient.CartanLatticeL2Proof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.LatticeQuotientVolumeBound
import Langlands.Representation.Smooth.FixedVectors.OrderProof
import Langlands.Covering.KazhdanPatterson.CoverModularCharacter
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Representation.Unitary.CentralQuotientForm
import Langlands.Representation.Unitary.SquareIntegrableProof
import Langlands.Representation.Aubert.General.AlternatingOperator

/-! # The sufficiency half of Casselman's criterion on a local cover of `GL_{s+1}` -/

noncomputable section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open BruhatTits.SpecialCompact HarishChandraSchwartz

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

section IntegralSubgroup

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpIntegralSubgroup_eq_comap :
    kpIntegralSubgroup σ =
      (Conductor.principalLevelSubgroup F s 0).comap (projection σ) := by
  rw [kpIntegralSubgroup, GeneralLinear.Iwasawa.integralRange_succ,
    Conductor.principalLevelSubgroup_zero]

/-- The preimage of the integral matrices is open in the cover. -/
theorem isOpen_kpIntegralSubgroup :
    @IsOpen σ.Extension D.topology (kpIntegralSubgroup σ : Set σ.Extension) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  rw [kpIntegralSubgroup_eq_comap]
  exact (Conductor.principalLevelOpenSubgroup F s 0).isOpen.preimage D.continuous_projection

include hn in
/-- The preimage of the integral matrices is compact in the cover. -/
theorem isCompact_kpIntegralSubgroup :
    @IsCompact σ.Extension D.topology (kpIntegralSubgroup σ : Set σ.Extension) := by
  let _ : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  let _ : T2Space (GeneralLinear (s + 1) F) := LocalFieldTopology.generalLinear_t2Space F (s + 1)
  exact D.isCompact_preimage (projection_surjective σ) (finite_ker_projection_set σ hn)
    (GeneralLinear.isCompact_integralRange F (s + 1))

/-- The preimage of the integral matrices as an open subgroup of the cover. -/
def kpIntegralOpenSubgroup : @OpenSubgroup σ.Extension _ D.topology :=
  @OpenSubgroup.mk σ.Extension _ D.topology (kpIntegralSubgroup σ) (isOpen_kpIntegralSubgroup σ D)

end IntegralSubgroup

section TorusCommutation

variable (ϖ : Fˣ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The central fundamental elements commute with the preimage of the diagonal torus. -/
theorem kpFundamentalCentral_commute_borel (a : Fin s) {m : σ.Extension}
    (hm : m ∈ kpStandardLevi σ ∅) : Commute (kpFundamentalCentral σ ϖ a) m := by
  apply pow_commute_of_commute_projection σ
  rw [projection_kpFundamentalLift, torus_eq_borel_blockScalar]
  obtain ⟨x, hx⟩ := (mem_kpStandardLevi σ _ m).mp hm
  rw [← hx]
  change (borelShape s).leviEmbedding F ((borelShape s).blockScalarLevi F _) *
      (borelShape s).leviEmbedding F x =
    (borelShape s).leviEmbedding F x *
      (borelShape s).leviEmbedding F ((borelShape s).blockScalarLevi F _)
  rw [← map_mul, ← map_mul, (borelShape s).blockScalarLevi_commute F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
set_option backward.isDefEq.respectTransparency false in
/-- The lattice elements commute with every element commuting with all central fundamental
elements. -/
theorem kpLatticeHom_commute {m : σ.Extension}
    (hm : ∀ a, Commute (kpFundamentalCentral σ ϖ a) m) (x : Multiplicative (Fin s → ℕ)) :
    Commute (kpLatticeHom σ ϖ x) m := by
  have hle : MonoidHom.mrange (MonoidHom.noncommPiCoprod
      (fun a => powersHom σ.Extension (kpFundamentalCentral σ ϖ a))
      (by
        intro a b _ x y
        exact (kpFundamentalCentral_commute σ ϖ a b).pow_pow x.toAdd y.toAdd)) ≤
      Submonoid.centralizer {m} := by
    rw [MonoidHom.noncommPiCoprod_mrange]
    refine iSup_le fun a => ?_
    rintro _ ⟨k, rfl⟩
    rw [Submonoid.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ((hm a).pow_left _).eq.symm
  have hmem := hle ⟨(MulEquiv.funMultiplicative (Fin s) ℕ) x, rfl⟩
  rw [Submonoid.mem_centralizer_iff] at hmem
  exact (hmem m (Set.mem_singleton m)).symm

end TorusCommutation

section Coefficients

variable {ϖ : Fˣ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpFundamentalCentral_mem_center (a : Fin s) :
    (⟨kpFundamentalCentral σ ϖ a, kpFundamentalCentral_mem σ ϖ a⟩ :
      kpStandardLevi σ (Finset.univ.erase a)) ∈
        Subgroup.center (kpStandardLevi σ (Finset.univ.erase a)) := by
  rw [Subgroup.mem_center_iff]
  intro m
  exact Subtype.ext (kpFundamentalCentral_commute_of_mem σ ϖ a m.2).symm

theorem kpStandardLevi_le_normalizer (J : Finset (Fin (s + 1 - 1))) :
    kpStandardLevi σ J ≤ Subgroup.normalizer (kpStandardUnipotent σ D hn J : Set σ.Extension) :=
  fun _ hm => (kpStandard_isSemidirectDecomposition σ D hn J).le_normalizer
    ((kpStandard_isSemidirectDecomposition σ D hn J).levi_le hm)

variable (ϖ) in
/-- The weight of the simple root `a`: the inverse Haar modulus of conjugation by the central
fundamental element of `a` on the lifted radical of `a`. -/
def kpCasselmanWeight (a : Fin s) : ℝ :=
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  ((HaarModulus.closedNormalizerCharacter (kpStandardUnipotent σ D hn (Finset.univ.erase a))
    (kpStandardUnipotent_isClosed σ D hn _)
    ⟨kpFundamentalCentral σ ϖ a, kpFundamentalCentral_mem_normalizer σ D hn a⟩ : ℝ≥0) : ℝ)⁻¹

variable (ϖ) in
/-- The strict central exponent hypothesis of Casselman's criterion: along every maximal
standard parabolic, every central exponent of the normalized Jacquet module has absolute value
below one at the central fundamental element. -/
def KPStrictJacquetExponents (A : letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.{0, u, v} ℂ σ.Extension) : Prop :=
  letI : TopologicalSpace σ.Extension := D.topology
  letI : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  letI : NonarchimedeanGroup (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (s + 1)
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  ∀ (a : Fin s) (χ : Subgroup.center (kpStandardLevi σ (Finset.univ.erase a)) →* ℂˣ),
    IsCentralExponent
      ((Aubert.General.normalizedJacquetFunctor
        (kpStandardUnipotent σ D hn (Finset.univ.erase a)) (kpStandardLevi σ (Finset.univ.erase a))
        (kpStandardUnipotent_isClosed σ D hn _)
        (kpStandardLevi_le_normalizer σ D hn _)).obj A).representation χ →
      ‖(χ ⟨⟨kpFundamentalCentral σ ϖ a, kpFundamentalCentral_mem σ ϖ a⟩,
        kpFundamentalCentral_mem_center σ a⟩ : ℂ)‖ < 1

variable (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)

include hϖ in
/-- Coefficient decay along the lattice of central fundamental elements under the strict
exponent hypothesis. -/
theorem kpLattice_coefficientBound
    (A : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ σ.Extension)
    (hA : letI : TopologicalSpace σ.Extension := D.topology; A.IsAdmissible)
    (hexp : KPStrictJacquetExponents σ D hn ϖ A) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (φ : SmoothDual A.representation) (w : A), ∃ a : Fin s → ℝ,
      (∀ i, 0 < a i ∧ a i ^ 2 * kpCasselmanWeight σ D hn ϖ i < 1) ∧ ∃ C : ℝ, 0 < C ∧
        ∀ q : Fin s → ℕ, ‖(φ : Module.Dual ℂ A)
          (A.representation (kpLatticeHom σ ϖ (Multiplicative.ofAdd q)) w)‖ ≤
            C * ∏ i, a i ^ q i := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (s + 1)
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro φ w
  obtain ⟨Kw, hw⟩ := A.isSmooth w
  obtain ⟨Kφ, hφ⟩ := φ.property
  obtain ⟨b, hb, hsub⟩ := exists_isKPGoodLevel_subset σ D hn (Kw ⊓ Kφ).mem_nhds_one
  let K := kpLevelOpenSubgroup σ D b
  have hle : K.toSubgroup ≤ Kw.toSubgroup ⊓ Kφ.toSubgroup := hsub
  have hwK : w ∈ fixedVectors A.representation K.toSubgroup :=
    fixedVectors_antitone A.representation (le_trans hle inf_le_left) hw
  have hφK : (φ : Module.Dual ℂ A) ∈ fixedVectors A.representation.dual K.toSubgroup :=
    fixedVectors_antitone A.representation.dual (le_trans hle inf_le_right) hφ
  have hup : ∀ (q : Fin s → ℕ) u, u ∈ K.toSubgroup ⊓ kpStandardUnipotent σ D hn ∅ →
      kpLatticeHom σ ϖ (Multiplicative.ofAdd q) * u *
        (kpLatticeHom σ ϖ (Multiplicative.ofAdd q))⁻¹ ∈ K := fun q u hu =>
    (hb.conj_mem_inf_unipotent σ D hn hϖ ∅ (fun i => latticeExponent (n := n) q (borelPos i))
      (fun i j hij => latticeExponent_antitone q (borelPos_strictMono hij).le)
      (projection_kpLatticeHom_eq_borel_blockScalar σ ϖ q) hu).1
  have hlow : ∀ (q : Fin s → ℕ) l, l ∈ K.toSubgroup ⊓ (kpOppositeBlockSplitting σ hn ∅).range →
      (kpLatticeHom σ ϖ (Multiplicative.ofAdd q))⁻¹ * l *
        kpLatticeHom σ ϖ (Multiplicative.ofAdd q) ∈ K := fun q l hl =>
    (hb.inv_conj_mem_inf_opposite σ D hn hϖ ∅ (fun i => latticeExponent (n := n) q (borelPos i))
      (fun i j hij => latticeExponent_antitone q (borelPos_strictMono hij).le)
      (projection_kpLatticeHom_eq_borel_blockScalar σ ϖ q) hl).1
  have hmid : ∀ (q : Fin s → ℕ) m, m ∈ K.toSubgroup ⊓ kpStandardLevi σ ∅ →
      (kpLatticeHom σ ϖ (Multiplicative.ofAdd q))⁻¹ * m *
        kpLatticeHom σ ϖ (Multiplicative.ofAdd q) ∈ K := by
    intro q m hm
    have hc := (kpLatticeHom_commute σ ϖ
      (fun a => kpFundamentalCentral_commute_borel σ ϖ a hm.2) (Multiplicative.ofAdd q)).eq
    rw [mul_assoc, ← hc, inv_mul_cancel_left]
    exact hm.1
  exact haarNormalizedLatticeCoefficientBound σ.Extension (Fin s) A hA K
    (isCompact_kpLevelSubgroup σ D b) (kpStandardUnipotent σ D hn ∅) (kpStandardLevi σ ∅)
    (kpOppositeBlockSplitting σ hn ∅).range (hb.factor σ D hn ∅) (kpLatticeHom σ ϖ) hup hlow hmid
    (fun a => kpStandardUnipotent σ D hn (Finset.univ.erase a))
    (fun a => kpStandardLevi σ (Finset.univ.erase a))
    (fun a => (kpOppositeBlockSplitting σ hn (Finset.univ.erase a)).range)
    (fun a => kpStandardUnipotent_isClosed σ D hn _)
    (fun a => kpStandardLevi_le_normalizer σ D hn _)
    (fun a => (hasIwahoriContractionBasisAt_kpFundamentalCentral σ D hn hϖ a).hasIwahoriContractionBasis)
    (fun a => ⟨⟨kpFundamentalCentral σ ϖ a, kpFundamentalCentral_mem σ ϖ a⟩,
      kpFundamentalCentral_mem_center σ a⟩)
    (fun a => kpLatticeHom_single σ ϖ a)
    (fun a => hb.kpFundamentalCentral_isIwahoriContraction σ D hn hϖ a)
    hexp ⟨w, hwK⟩ φ hφK

end Coefficients

section Assembly

variable {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)

omit [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem sum_smul_single (q : Fin s → ℕ) :
    ∑ a, q a • (Pi.single a 1 : Fin s → ℤ) = fun a => (q a : ℤ) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

set_option maxHeartbeats 1000000 in
include hϖ in
/-- **Casselman's criterion, sufficiency half, on a local cover of `GL_{s+1}`.** An admissible
smooth representation with a unitary central character whose normalized Jacquet modules along
the maximal standard parabolics have strictly contracting central exponents at the central
fundamental elements is square integrable modulo the center, for every Haar measure on the
quotient by the center. -/
theorem kpSquareIntegrable_of_strictJacquetExponents
    (A : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ σ.Extension)
    (hA : letI : TopologicalSpace σ.Extension := D.topology; A.IsAdmissible)
    (c : letI : TopologicalSpace σ.Extension := D.topology
      UnitaryCentralCharacter A.representation)
    (hexp : KPStrictJacquetExponents σ D hn ϖ A) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : MeasurableSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := borel _
    letI : BorelSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := ⟨rfl⟩
    ∀ (μ : Measure (σ.Extension ⧸ Subgroup.center σ.Extension)) [μ.IsHaarMeasure],
      IsSquareIntegrableModCenter A.representation μ := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : MeasurableSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := borel _
  let _ : BorelSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := ⟨rfl⟩
  intro μ _
  obtain ⟨T, hT, hcover⟩ := exists_kpCartanCover σ hn hϖ
  obtain ⟨b, hb, hsub⟩ := exists_isKPGoodLevel_subset σ D hn
    ((isOpen_kpIntegralSubgroup σ D).mem_nhds (kpIntegralSubgroup σ).one_mem)
  have hw : ∀ a, 0 ≤ kpCasselmanWeight σ D hn ϖ a := fun a => by
    unfold kpCasselmanWeight
    positivity
  have hray : ∀ a, doubleCosetIndex (kpLevelOpenSubgroup σ D b).toSubgroup
      (kpLatticeHomZ σ ϖ (Multiplicative.ofAdd (Pi.single a 1))) ≠ 0 ∧
      (doubleCosetIndex (kpLevelOpenSubgroup σ D b).toSubgroup
        (kpLatticeHomZ σ ϖ (Multiplicative.ofAdd (Pi.single a 1))) : ℝ) ≤
          kpCasselmanWeight σ D hn ϖ a := by
    intro a
    rw [kpLatticeHomZ_single]
    exact hb.doubleCosetIndex_kpFundamentalCentral σ D hn hϖ a
  have hLK : (kpLevelOpenSubgroup σ D b).toSubgroup ≤ (kpIntegralOpenSubgroup σ D).toSubgroup :=
    hsub
  have hKc : IsCompact ((kpIntegralOpenSubgroup σ D : OpenSubgroup σ.Extension) :
      Set σ.Extension) := isCompact_kpIntegralSubgroup σ D hn
  have hLc : IsCompact ((kpLevelOpenSubgroup σ D b : OpenSubgroup σ.Extension) :
      Set σ.Extension) := isCompact_kpLevelSubgroup σ D b
  obtain ⟨Dv, hDv, hvol⟩ := latticeCentralQuotientVolume (kpIntegralOpenSubgroup σ D)
    (kpLevelOpenSubgroup σ D b) hKc hLc hLK (kpLatticeHomZ σ ϖ)
    (fun a => (Pi.single a 1 : Fin s → ℤ)) (kpCasselmanWeight σ D hn ϖ) hw hray T hT μ
  apply cartanLatticeL2 σ.Extension A (Fin s) (fun q => kpLatticeHom σ ϖ (Multiplicative.ofAdd q))
    (kpCasselmanWeight σ D hn ϖ) hw (kpIntegralSubgroup σ) T hT hcover A.representation hA c μ
  · refine ⟨Dv, hDv.le, fun q t ht => ?_⟩
    have h := (hvol q t ht).2
    rw [sum_smul_single, kpLatticeHomZ_natCast] at h
    exact h
  · intro φ w
    obtain ⟨a, ha, C, hC, hbound⟩ := compactTranslateLatticeBound σ.Extension A A.representation
      A.isSmooth (Fin s) (fun q => kpLatticeHom σ ϖ (Multiplicative.ofAdd q))
      (kpCasselmanWeight σ D hn ϖ) (kpLattice_coefficientBound σ D hn hϖ A hA hexp)
      (kpIntegralSubgroup σ) (kpIntegralSubgroup σ) T (isCompact_kpIntegralSubgroup σ D hn)
      (isCompact_kpIntegralSubgroup σ D hn) hT φ w
    exact ⟨a, fun i => ⟨(ha i).1.le, (ha i).2⟩, C, hC.le, hbound⟩

end Assembly

section Unitarity

include hn in
/-- An irreducible smooth representation of the cover that is square integrable modulo the
center for every Haar measure on the central quotient is unitarizable. The cover is unimodular
(`kpCover_modularCharacter`), so Haar measures on the central quotient are right invariant. -/
theorem kp_isUnitarizable_of_squareIntegrable
    (A : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ σ.Extension)
    (hirr : letI : TopologicalSpace σ.Extension := D.topology; A.IsIrreducible)
    (hsq : letI : TopologicalSpace σ.Extension := D.topology
      letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
      letI : MeasurableSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := borel _
      letI : BorelSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := ⟨rfl⟩
      ∀ (μ : Measure (σ.Extension ⧸ Subgroup.center σ.Extension)) [μ.IsHaarMeasure],
        IsSquareIntegrableModCenter A.representation μ) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsUnitarizable A.representation := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (s + 1)
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : T2Space (GeneralLinear (s + 1) F) := LocalFieldTopology.generalLinear_t2Space F (s + 1)
  let _ : T2Space σ.Extension := D.t2Space
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : Finite (rootsOfUnity n F) := inferInstance
  let _ : SecondCountableTopology σ.Extension := localSplit_secondCountableTopology σ D
  let _ : NonarchimedeanGroup (GeneralLinear (s + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (s + 1)
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let _ : MeasurableSpace σ.Extension := borel _
  let _ : BorelSpace σ.Extension := ⟨rfl⟩
  let _ : MeasurableSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := borel _
  let _ : BorelSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := ⟨rfl⟩
  let μQ : Measure (σ.Extension ⧸ Subgroup.center σ.Extension) := Measure.haar
  have : μQ.IsMulRightInvariant :=
    Haar.centralQuotient_isMulRightInvariant (kpCover_modularCharacter σ D hn) μQ
  exact squareIntegrableUnimodularUnitarity σ.Extension
    (Aubert.General.compactOpenCofinal_of_nonarchimedean _) A A.representation μQ hirr (hsq μQ)

end Unitarity

end Langlands.KazhdanPatterson
