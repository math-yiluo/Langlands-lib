import Langlands.Endoscopy.Weighted.ScalarCompactOrder
import Langlands.Endoscopy.Weighted.LocalOrbitStandardProof
import Langlands.Endoscopy.Weighted.PairedLocalMass

/-! # Positive normalization one rational class at a time -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction Filter Topology TopologicalSpace
open scoped CategoryTheory.MonObj NNReal ENNReal ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme Langlands.AlgebraicGeometry.PointTopology Plancherel Langlands.Ngo.Nonstandard

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace LieSumData
variable (D : LieSumData F) (m n : D.Measures) (c : D.C)

/-- The contribution of one rational class in the positive normalization. -/
def positiveTerm : ℂ :=
  ((m.dt c (D.positiveSet c)).toNNReal : ℂ) * D.unitTerm m c

theorem positiveValue_eq_sum :
    letI := Fintype.ofFinite D.C
    D.positiveValue m = ∑ c, D.positiveTerm m c := rfl

/-- The stabilizer Haar scalar can vary independently at every class. -/
theorem positiveTerm_eq [T2Space D.G] [SecondCountableTopology D.G] :
    D.positiveTerm m c = D.positiveTerm n c := by
  have : LocallyCompactSpace (stabilizer D.G (D.point c)) := (D.closed c).locallyCompactSpace
  have : SecondCountableTopology (stabilizer D.G (D.point c)) :=
    inferInstanceAs (SecondCountableTopology (stabilizer D.G (D.point c) : Set D.G))
  let a := Measure.haarScalarFactor (m.dt c) (n.dt c)
  have ha : 0 < a := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hd : m.dt c = a • n.dt c := Measure.isMulLeftInvariant_eq_smul _ _
  have hv : m.ν c = a⁻¹ • n.ν c := by
    have he := (n.compatible c).smul_eq_smul (D.closed c) (m.compatible c)
      (one_smul ℝ≥0 D.dg).symm hd
    rw [one_smul] at he
    rw [← he, inv_smul_smul₀ ha.ne']
  have hterm : D.unitTerm m c = (a : ℂ)⁻¹ * D.unitTerm n c := by
    unfold unitTerm weightedLieIntegral arthurIntegral
    rw [hv, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
      NNReal.coe_inv, Complex.ofReal_inv]
    ac_rfl
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold positiveTerm
  rw [hterm, hd, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_coe, NNReal.coe_mul, Complex.ofReal_mul, mul_assoc, mul_left_comm _ _
      (D.unitTerm n c), ← mul_assoc, mul_inv_cancel₀ ha', one_mul]

theorem positiveValue_eq_of_measures [T2Space D.G] [SecondCountableTopology D.G] :
    D.positiveValue m = D.positiveValue n := by
  rw [positiveValue_eq_sum, positiveValue_eq_sum]
  exact Finset.sum_congr rfl fun c _ => D.positiveTerm_eq m n c

private local instance (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left] :
    TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X

/-- The largest compact has mass one for a standard measure. Apply the relative
index formula after transporting that measure to the torus of this class. -/
theorem standard_positive_mass (hm : m.Standard)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (hT : IsTorus T.toGrp) (f : rationalPoints T.toGrp ≃ₜ* stabilizer D.G (D.point c)) :
    ((m.dt c (D.positiveSet c)).toNNReal : ℂ) = (compactOrder T hT : ℂ)⁻¹ := by
  let : MeasurableSpace (rationalPoints T.toGrp) := borel _
  let : BorelSpace (rationalPoints T.toGrp) := ⟨rfl⟩
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  let K := rationalCommonNormKernel T.toGrp
  let P := torusPositive T hT
  have hK : IsCompact (K : Set (rationalPoints T.toGrp)) := torusNormKernelCompactness F T.toGrp hT
  obtain ⟨ho, -, hp, -⟩ := torusPositive_properties T hT
  have hKo := Subgroup.isOpen_mono hp ho
  have hP : D.positiveSet c = f.symm ⁻¹' (P : Set (rationalPoints T.toGrp)) := by
    ext x
    change Tendsto (fun k : ℕ => x ^ (ringChar 𝓀[F] ^ k)) atTop (𝓝 1) ↔
      Tendsto (fun k : ℕ => (f.symm x) ^ (ringChar 𝓀[F] ^ k)) atTop (𝓝 1)
    rw [f.symm.toHomeomorph.isEmbedding.isInducing.tendsto_nhds_iff]
    change Tendsto (f.symm ∘ _) _ (𝓝 (f.symm 1)) ↔ _
    simp only [Function.comp_def, map_pow, map_one]
  obtain ⟨H, hc, hmax, hmass⟩ := hm c
  have hH : H = K.comap f.symm.toMulEquiv.toMonoidHom := by
    refine le_antisymm (Subgroup.map_le_iff_le_comap.mp ?_) (hmax _ ?_)
    · exact compactSubgroup_le_rationalCommonNormKernel T.toGrp _ (hc.image f.symm.continuous)
    · exact f.symm.toHomeomorph.isCompact_preimage.mpr hK
  let dt := (m.dt c).map f.symm
  have : dt.IsHaarMeasure := f.symm.isHaarMeasure_map _
  have hf : Measurable f.symm := f.symm.continuous.measurable
  have h : (compactOrder T hT : ℝ≥0∞) * m.dt c (D.positiveSet c) = 1 := by
    rw [hP, ← Measure.map_apply hf ho.measurableSet, ← hmass, hH]
    exact (Haar.relIndex_mul_measure dt K P hK hKo ho hp).trans (Measure.map_apply hf hKo.measurableSet)
  have he := congrArg ENNReal.toNNReal h
  rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast, ENNReal.toNNReal_one] at he
  exact eq_inv_of_mul_eq_one_right (by exact_mod_cast he)

end LieSumData

namespace LocalLieFamily
open Nonstandard
open scoped RationalLie GeometricLie

variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  (U : LocalLieFamily C e) (b : RegularParameter π ρ S)

/-- Express a positive term by the standard term using its own torus index. -/
theorem positiveTerm_eq_standard (c : (U.family.data b).C) (hs : U.Standard) :
    (U.family.data b).positiveTerm (U.family.measures b) c =
      ((U.stabilizerTorus b c).compactOrder : ℂ)⁻¹ *
        (U.family.data b).unitTerm (U.family.measures b) c := by
  let R := U.stabilizerTorus b c
  have := R.affine
  have hi : IsClosedSubgroup C.i := by
    let p := C.parabolics.chart 0
    exact p.inclusion ▸ p.levi.isClosedSubgroup.comp p.parabolic.isClosedSubgroup
  let : TopologicalSpace (rationalPoints R.T.toGrp) := rationalPointTopology F R.T.X
  let : TopologicalSpace (rationalPoints C.G) := rationalPointTopology F C.G.X
  obtain ⟨f, -⟩ := LocalOrbit.ambient_stabilizer C.i hi (U.leviPoint b c)
    ((U.orbit b).inside c) R.j R.maximal.2.1 R.centralizes (Iso.refl _)
  exact congrArg (· * (U.family.data b).unitTerm (U.family.measures b) c)
    ((U.family.data b).standard_positive_mass (U.family.measures b) c (hs b) R.maximal.1 f)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
