import Langlands.Covering.KazhdanPatterson.KPGlobalizeComponents
import Langlands.Covering.KazhdanPatterson.KPIntegralAuxiliary

/-! # Integral auxiliary pairs supported over the Iwahori radical -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open MeasureTheory GeneralLinear JacquetLanglands BaseChange HarmonicAnalysis
  AffineGeneric ValuativeRel LocalField KTheory IsDedekindDomain NumberField
open NormalizedTwoCocycle.Extension (projection)
open GlobalClassFieldTheory.Reciprocity Global Automorphic TraceFormula
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open private valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one
  residue_natCast_ne_zero_of_valuation_eq_one from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
open private KPTracePlace.root_trace KPTracePlace.factor_tame from
  Langlands.Covering.KazhdanPatterson.KPAffineIntegralPair

namespace KPTracePlace
variable {m n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace m n c)

/-- The two support conditions make the auxiliary traces insensitive to
unramified determinant twists. -/
def IwahoriPair (x : p.Test) : Prop :=
  p.IntegralPair x ∧ (∀ g, x.1 g ≠ 0 → g ^ n ∈ iwahoriRadical m) ∧
    ∀ y, x.2 y ≠ 0 → projection p.G y ∈ iwahoriRadical m

set_option maxHeartbeats 2500000 in
private theorem exists_iwahoriPair (habs : residueNormalizedAbsoluteValue p.F (n : p.F) = 1)
    (hω : p.ω = 1) {ϖ : p.Fˣ} {ψ : AddChar (Residue p.F) ℂ}
    (hϖ : Iwasawa.IsUniformizingElement (valuation p.F) ϖ) (hψ : ψ ≠ 1)
    (ht : Character.distribution p.μ p.π.representation p.hs.isAdmissible
        (affineGenericTest ϖ ψ (fun _ => 1)) = (p.μ.real (iwahoriRadical (F := p.F) m : Set p.Lin) : ℂ)) :
    ∃ x : p.Test, p.IwahoriPair x := by
  have hk : (n : Residue p.F) ≠ 0 := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)
  have hA (a : rootsOfUnity n p.F) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨S,ho,hc,hs,hi,hs'⟩ := kpAffineSplitting p.G p.D hA hk
  let r := fun _ : Fin (m+1) => (n : Residue p.F)⁻¹
  have hr : ∀ i, r i ≠ 0 := fun _ => inv_ne_zero hk
  let f := kpAffineRootSum n ϖ ψ r
  let ft := kpAffinePullback S ho hc p.D.continuous_projection (affineGenericTest ϖ ψ r)
  refine ⟨(f,ft), ?_, ?_, ?_⟩
  rotate_left
  · intro g hg
    by_contra hn
    apply hg
    change kpAffineRootSum n ϖ ψ r g = 0
    rw [kpAffineRootSum.formula]
    refine Finset.sum_eq_zero fun z _ => testFunction_of_not_mem _ _ _ fun hz => hn ?_
    rw [← kpAffine_scalar_pow z g]
    exact Subgroup.pow_mem _ hz _
  · intro y hy
    have h : y ∈ S := Classical.byContradiction fun hz => hy (kpAffinePullback.of_notMem
      (ho := ho) (hc := hc) (hp := p.D.continuous_projection) hz _)
    rw [← hs]
    exact Subgroup.mem_map_of_mem _ h
  have hft : IsCoverSupercuspForm p.G ft ∧ HasVanishingNonEllipticCoverOrbitalIntegrals p.G ft :=
    kpAffineCoverOrbit hϖ hψ hr hA hk hs hs'
  have hv : p.μ (iwahoriRadical (F := p.F) m : Set p.Lin) = p.ν (S : Set p.E) := by
    rw [← hs]
    exact kpSheetVolume p.D.isOpenMap_projection (kpLocalSheetMeasure p.D p.ν).choose_spec.2 ho hc hi
  have hl : p.linear (f,ft) = (p.ν.real (S : Set p.E) : ℂ) * ((n / kpCenterDegree (m+1) n c : ℕ) : ℂ) := by
    change p.factor * Character.distribution p.μ p.π.representation p.hs.isAdmissible f = _
    rw [KPTracePlace.root_trace p hω hk ht, ← mul_assoc, KPTracePlace.factor_tame p habs, measureReal_def, hv, mul_comm]
    rfl
  refine ⟨?_, hft.1, kpAffineRootSum.vanishing hϖ hψ hr hk, hft.2,
    kpAffineGenericMatch (ho := ho) (hc := hc) (hp := p.D.continuous_projection)
      p.hn p.hζ p.K p.H c p.hH p.diagonal habs hi hs' p.ε hϖ hψ hr, ?_, ?_, ?_⟩
  · exact fun B hB μ hμ => (kpAffineRootSum.cusp hϖ hψ hr hk B hB μ hμ).2
  · intro μ _
    obtain ⟨ν,hν,h⟩ := kpAffineGenericCentral p.hn p.hζ p.K p.H c p.hH p.diagonal habs p.D μ
    exact ⟨ν,hν,fun ω hω' => h S ho hc hs hi hs' p.ε ω hω' ϖ ψ r hϖ hψ hr⟩
  · rw [hl]
    have hd := kpCenterDegree_dvd (m+1) n c
    have hpos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd) (Nat.pos_of_dvd_of_pos hd (NeZero.pos n))
    have hvol : 0 < p.ν.real (S : Set p.E) := ENNReal.toReal_pos
      (ho.measure_pos p.ν ⟨1,S.one_mem⟩).ne' hc.measure_lt_top.ne
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hvol.ne') (Nat.cast_ne_zero.mpr hpos.ne')
  · intro a
    rw [hl]
    exact kpAffineCoverTrace p.G p.H c p.hn hA p.diagonal (hilbertNormResiduePairing_skew p.hζ p.hH)
      (hilbertNormResiduePairing_radical p.hζ p.hH) p.ν S ho hc p.D.continuous_projection hs hs'
      hϖ ψ (n : Residue p.F)⁻¹ p.ε a.L.obj.representation a.ha a.L.property

private theorem twisted_eq (s : p.TwistedModel) (x : p.Test)
    (hx : ∀ g, x.1 g ≠ 0 → s.χ (determinant g) = 1) : p.twistedLinear s x = p.linear x := by
  let d := s.χ.comp (determinant (n := m+1))
  have hd : IsOpen (d.ker : Set p.Lin) := s.ho.preimage GeneralLinear.determinantContinuous.continuous
  have ha := (isAdmissible_twist_iff d p.π.representation hd).mpr p.hs.isAdmissible
  have hl := (isLocallyConstant_of_isOpen_character_ker d hd).comp Units.val
  have hf : Character.weightedTest d hl x.1 = x.1 := by
    ext g
    change (s.χ (determinant g) : ℂ) * x.1 g = _
    by_cases h : x.1 g = 0
    · rw [h,mul_zero]
    rw [hx g h, Units.val_one, one_mul]
  unfold twistedLinear linear
  rw [← Character.distribution_eq_of_equiv p.μ ha s.ha s.equiv,
    Character.distribution_twist_weightedTest p.μ _ p.hs.isAdmissible d hl ha, hf]

end KPTracePlace

namespace KPTraceCoverData
open scoped KPTracePlace
variable {K : Type} [Field K] [NumberField K] {n m : ℕ} [NeZero n] {c : ℤ}
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (m+1) c)
local notation "Place" => HeightOneSpectrum (𝓞 K)

private theorem val_one (v : Place) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (d : G →* (FiniteCompletion K v)ˣ) (hd : Continuous d) (S : Subgroup G)
    (hs : IsCompact (S : Set G)) {g : G} (hg : g ^ n ∈ S) :
    Valued.v (d g : FiniteCompletion K v) = 1 := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let u := (Units.map Valued.v.restrict.toMonoidHom).comp d
  let H := (u.comp S.subtype).ker
  have ho : IsOpen (H : Set S) := by
    have he : (H : Set S) = {x : S | Valued.v.restrict (d x : FiniteCompletion K v) = 1} := by
      ext x
      exact Units.ext_iff
    rw [he]
    exact (Valued.isOpen_sphere _ one_ne_zero).preimage
      (Units.continuous_val.comp (hd.comp continuous_subtype_val))
  have : Finite (S ⧸ H) := Subgroup.quotient_finite_of_isOpen H ho
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hx : u ((g ^ n) ^ H.index) = 1 := H.pow_index_mem (⟨g ^ n, hg⟩ : S)
  apply (Valued.v.restrict_eq_one_iff (x := (d g).val)).mp
  apply (pow_eq_one_iff_of_nonneg zero_le (NeZero.ne n)).mp
  apply (pow_eq_one_iff_of_nonneg zero_le (Subgroup.FiniteIndex.index_ne_zero (H := H))).mp
  rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow]
  exact congrArg Units.val hx

/-- A realized unramified twist leaves the linear trace at the auxiliary
pair unchanged. -/
theorem twistedLinear_iwahoriPair [CompactSpace (AdeleQuotient K)]
    {v : Place} {e : FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
    (he : Continuous e.symm) {R : CuspidalOperatorRealization K m} {a : C.Component v}
    {s : (C.tracePlace a).TwistedModel} (hs : C.RealizedTwist R e a s)
    {x : (C.tracePlace a).Test} (hx : (C.tracePlace a).IwahoriPair x) :
    (C.tracePlace a).twistedLinear s x = (C.tracePlace a).linear x := by
  apply KPTracePlace.twisted_eq
  intro g hg
  let d : (C.tracePlace a).Lin →* (FiniteCompletion K v)ˣ :=
    (Units.map e.symm.toMonoidHom).comp determinant
  have hd : Continuous d := (he.units_map e.symm.toMonoidHom).comp
    (GeneralLinear.determinantContinuous (n := m+1) (R := (C.tracePlace a).F)).continuous
  have heq : Units.map e.toMonoidHom (d g) = determinant g :=
    Units.ext (e.apply_symm_apply (determinant g).val)
  have h := hs.1 (d g) (val_one v d hd _ isCompact_iwahoriRadical (hx.2.1 g hg))
  rwa [heq] at h

/-- At a tame place one can prescribe a supercuspidal component with trivial
central character and an integral pair with controlled supports. -/
def IwahoriAuxiliaryStatement : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n m : ℕ} [NeZero n] {c : ℤ}
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (m+1) c),
    0 < m → ∀ v : HeightOneSpectrum (𝓞 K), HeightOneSpectrum.adicAbv K v (n : K) = 1 →
    ∃ a : C.Component v, IsSupercuspidal a.π.representation ∧ a.ω = 1 ∧
      ∃ x : (C.tracePlace a).Test, (C.tracePlace a).IwahoriPair x

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

set_option maxHeartbeats 2000000 in
theorem iwahoriAuxiliary : IwahoriAuxiliaryStatement := by
  intro K _ _ n m _ c hζ C hm v hv
  let E := (HeightOneSpectrum.adicAbv K v).Completion
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let : MeasurableSpace (GeneralLinear (m+1) E) := borel _
  have : BorelSpace (GeneralLinear (m+1) E) := ⟨rfl⟩
  obtain ⟨D⟩ := C.exists_twistedSplitting v
  obtain ⟨ϖ,hϖ⟩ := Iwasawa.exists_isUniformizingElement E
  let := Fintype.ofFinite (Residue E)
  obtain ⟨ψ,hψ⟩ := exists_addChar_ne_one (k := Residue E)
  obtain ⟨π,hi,hsc,hact,hs,ht⟩ := kpAffineUnitTrace hm hϖ hψ
  let t : C.Component v := ⟨D,π,hs,hi,1,hact,fun _ => rfl⟩
  refine ⟨t,hsc,rfl,?_⟩
  have hμ (p : KPTracePlace m n c) : p.μ.IsHaarMeasure := inferInstance
  exact KPTracePlace.exists_iwahoriPair (C.tracePlace t) (kpFiniteAuxiliary_abs v hv) rfl hϖ hψ
    (@ht (C.tracePlace t).μ (hμ _))

end KPTraceCoverData
end Langlands.KazhdanPatterson
