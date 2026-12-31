import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.Global.LocalModularCharacter.ComparisonMeasure
import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient

/-! # Relative indices under conjugation and linear contraction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Iwahori

open MeasureTheory HarmonicAnalysis LocalField
open scoped NNReal ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem open_conj {J : Subgroup G} (ho : IsOpen (J : Set G)) (g : G) :
    IsOpen (J.map (MulAut.conj g).toMonoidHom : Set G) := by
  have h : (J.map (MulAut.conj g).toMonoidHom : Set G) = (fun x => g⁻¹ * x * g) ⁻¹' J := by
    ext x
    rw [SetLike.mem_coe, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    rfl
  rw [h]
  exact ho.preimage (by fun_prop)

private theorem inv_modulus_le_index [LocallyCompactSpace G] [SecondCountableTopology G]
    (J : Subgroup G) (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (g : G) :
    (Measure.modularCharacter g : ℝ)⁻¹ ≤
      ((J.map (MulAut.conj g).toMonoidHom).relIndex J : ℝ) := by
  borelize G
  let μ : Measure G := Measure.haar
  let K := J.map (MulAut.conj g).toMonoidHom
  have hKo : IsOpen (K : Set G) := open_conj ho g
  have hKc : IsCompact (K : Set G) := hc.image (IsTopologicalGroup.continuous_conj g)
  have hscale : μ.real (K : Set G) = (Measure.modularCharacter g : ℝ) * μ.real (J : Set G) := by
    change μ.real ((fun x => g * x * g⁻¹) '' (J : Set G)) = _
    rw [measureReal_def, Global.LocalModularCharacter.measure_conj_image,
      ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def]
  have hmass := Haar.relIndex_mul_measure μ J (K ⊓ J) hc ho (hKo.inter ho) inf_le_right
  rw [Subgroup.inf_relIndex_right] at hmass
  apply_fun ENNReal.toReal at hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, ← measureReal_def] at hmass
  have hpos : 0 < μ.real (J : Set G) :=
    ENNReal.toReal_pos (ho.measure_pos μ ⟨1, J.one_mem⟩).ne' hc.measure_ne_top
  have hmod : 0 < (Measure.modularCharacter g : ℝ) :=
    NNReal.coe_pos.mpr (pos_of_ne_zero ((Group.isUnit g).map Measure.modularCharacter).ne_zero)
  rw [inv_le_iff_one_le_mul₀ hmod]
  apply le_of_mul_le_mul_right _ hpos
  rw [one_mul]
  calc
    _ = (K.relIndex J : ℝ) * μ.real (↑(K ⊓ J : Subgroup G)) := hmass.symm
    _ ≤ (K.relIndex J : ℝ) * μ.real (K : Set G) :=
      mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left hKc.measure_ne_top)
        (Nat.cast_nonneg _)
    _ = _ := by rw [hscale]; dsimp only [K]; ring

/-- Restrict a compact open subgroup to a closed subgroup containing the
conjugating element. The inverse modulus there bounds the ambient index. -/
theorem inv_modulus_le_relIndex [SecondCountableTopology G] (Q : Subgroup G)
    (hQ : IsClosed (Q : Set G)) [LocallyCompactSpace Q]
    (J : Subgroup G) (ho : IsOpen (J : Set G)) (hc : IsCompact (J : Set G)) (g : Q) :
    (Measure.modularCharacter g : ℝ)⁻¹ ≤
      ((J.map (MulAut.conj g.val).toMonoidHom).relIndex J : ℝ) := by
  let H := J.comap Q.subtype
  let K := J.map (MulAut.conj g.val).toMonoidHom
  have hHo : IsOpen (H : Set Q) := ho.preimage continuous_subtype_val
  have hHc : IsCompact (H : Set Q) := hQ.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hmap : H.map (MulAut.conj g).toMonoidHom = K.comap Q.subtype := by
    ext x
    simp only [K, H, Subgroup.mem_comap, Subgroup.mem_map_equiv, MulAut.conj_symm_apply,
      map_mul, map_inv, Subgroup.coe_subtype]
  have hfin : K.relIndex J ≠ 0 :=
    (Haar.finiteIndex_subgroupOf_compact_open J K hc (open_conj ho g.val)).index_ne_zero
  have hle : H.map Q.subtype ≤ J := Subgroup.map_comap_le _ _
  let : SecondCountableTopology Q := TopologicalSpace.secondCountableTopology_induced Q G Subtype.val
  have h := inv_modulus_le_index H hHo hHc g
  rw [hmap, Subgroup.relIndex_comap] at h
  exact h.trans (Nat.cast_le.mpr (Subgroup.relIndex_le_of_le_right hle hfin))

end Group

section Linear

variable {F V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V]

private theorem index_measure [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddLeftInvariant] (J K : AddSubgroup V)
    (hc : IsCompact (J : Set V)) (ho : IsOpen (J : Set V)) (ho' : IsOpen (K : Set V))
    (h : K ≤ J) : (K.relIndex J : ℝ) * μ.real K = μ.real J := by
  let : MeasurableSpace (Multiplicative V) := ‹MeasurableSpace V›
  let : BorelSpace (Multiplicative V) := ‹BorelSpace V›
  let ν : Measure (Multiplicative V) := μ
  have : ν.IsMulLeftInvariant :=
    ⟨fun x => Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := μ) x.toAdd⟩
  have hm := Haar.relIndex_mul_measure ν J.toSubgroup K.toSubgroup hc ho ho' h
  rw [AddSubgroup.relIndex_toSubgroup] at hm
  apply_fun ENNReal.toReal at hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hm
  exact hm

/-- If the inverse of a linear automorphism takes an open compact lattice
into itself, the index is the absolute value of the forward determinant. -/
theorem relIndex_eq_det (T : V ≃ₗ[F] V) (J K : AddSubgroup V)
    (hc : IsCompact (J : Set V)) (ho : IsOpen (J : Set V)) (ho' : IsOpen (K : Set V))
    (h : K ≤ J) (hT : ∀ x, T x ∈ J ↔ x ∈ K) :
    (K.relIndex J : ℝ) = residueNormalizedAbsoluteValue F (LinearMap.det T.toLinearMap) := by
  let := IsModuleTopology.isTopologicalAddGroup F V
  let := locallyCompactSpace_of_finiteDimensional F V
  let := secondCountableTopology_of_finiteDimensional F V
  borelize V
  let μ : Measure V := Measure.addHaar
  have hm : Measurable T := (IsModuleTopology.continuous_of_linearMap T.toLinearMap).measurable
  have hmap : μ.map T (J : Set V) = μ (K : Set V) := by
    rw [Measure.map_apply hm ho.measurableSet, show T ⁻¹' (J : Set V) = (K : Set V) from
      Set.ext hT]
  have hpos : 0 < μ.real (J : Set V) :=
    ENNReal.toReal_pos (ho.measure_pos μ ⟨0, J.zero_mem⟩).ne' hc.measure_ne_top
  have hm' := index_measure μ J K hc ho ho' h
  rw [map_linearEquiv_addHaar, Measure.smul_apply] at hmap
  have he := (haarAbsoluteValueComparison F).1 (LinearEquiv.det T : F)
  rw [LinearHaarScaling.Internal.absE_units, ENNReal.coe_toReal, LinearEquiv.coe_det] at he
  have hd : 0 < (distribHaarChar F (LinearEquiv.det T) : ℝ) :=
    NNReal.coe_pos.mpr distribHaarChar_pos
  rw [← he, ← div_eq_one_iff_eq hd.ne', div_eq_mul_inv]
  apply mul_right_cancel₀ hpos.ne'
  rw [mul_assoc, one_mul]
  refine Eq.trans (congrArg ((K.relIndex J : ℝ) * ·) ?_) hm'
  rw [measureReal_def, measureReal_def, ← hmap, ENNReal.smul_def, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv]

end Linear
end Langlands.Endoscopy.Weighted.Facet.Iwahori
