import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixSteps

/-! # Intertwining radicals of standard Levi subgroups

See `PrincipalSeriesLeviProducts.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear PrincipalSeries PrincipalSeries.BorelData

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n}
  {σ τ ρ : C.unitary.W → Equiv.Perm (Fin n)}

omit [NeZero n] in
private theorem index_lt_of_coordinateBlock_lt (b : BlockShape n) {i j : Fin n}
    (h : b.coordinateBlock i < b.coordinateBlock j) : i < j := by
  have hlt := b.index_lt_index_of_block_lt h (b.indexEquiv.symm i).2 (b.indexEquiv.symm j).2
  change b.indexEquiv (b.indexEquiv.symm i) < b.indexEquiv (b.indexEquiv.symm j) at hlt
  simpa using hlt

variable (P : StandardLeviShape C.unitary) (hσ : C.IsMirrorFamily σ)
  (hP : ∀ w i, (P.blocks w).coordinateBlock (σ w i) = (P.blocks w).coordinateBlock i)

include hP in
theorem intertwiningRadical_le_standardLevi :
    C.principalSeriesBorel.intertwiningRadical (C.permRepresentative hσ) ≤ C.standardLevi P := by
  intro u hu
  apply (C.mem_standardLevi_iff_entry P u).mpr
  intro w i j hij
  by_contra hn
  obtain ⟨hl, hr⟩ := reverses_of_mem_intertwiningRadical hσ hu
    (fun h => hij (congrArg (P.blocks w).coordinateBlock h)) hn
  have hlt := lt_of_le_of_ne (le_of_not_gt fun h =>
    hl.not_gt (index_lt_of_coordinateBlock_lt _ h)) hij
  change (σ w)⁻¹ j < (σ w)⁻¹ i at hr
  apply hr.not_gt
  apply index_lt_of_coordinateBlock_lt (P.blocks w)
  rw [← hP w ((σ w)⁻¹ i), ← hP w ((σ w)⁻¹ j)]
  simpa using hlt

variable (h2 : IsUnit (2 : S)) in
/-- The radical in the Levi maps isomorphically to the entire ambient radical. -/
def leviRadicalEquiv :
    (C.standardLeviPrincipalSeriesBorel P).intertwiningRadical
      (C.leviPermRepresentative h2 P hσ hP) ≃ₜ*
    C.principalSeriesBorel.intertwiningRadical (C.permRepresentative hσ) where
  toFun u := ⟨u.val.val, u.property⟩
  invFun u := ⟨⟨u.val, intertwiningRadical_le_standardLevi P hσ hP u.property⟩, u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (h2 : IsUnit (2 : S))

theorem levi_hasRadicalProduct (hτ : C.IsMirrorFamily τ) (hρ : C.IsMirrorFamily ρ)
    (hτP : ∀ w i, (P.blocks w).coordinateBlock (τ w i) = (P.blocks w).coordinateBlock i)
    (hρP : ∀ w i, (P.blocks w).coordinateBlock (ρ w i) = (P.blocks w).coordinateBlock i)
    (h : HasRadicalProduct (C.permRepresentative hσ) (C.permRepresentative hρ)
      (C.permRepresentative hτ)) :
    HasRadicalProduct (C.leviPermRepresentative h2 P hσ hP)
      (C.leviPermRepresentative h2 P hρ hρP) (C.leviPermRepresentative h2 P hτ hτP) := by
  let E := (leviRadicalEquiv P hρ hρP h2).toHomeomorph.prodCongr
    (leviRadicalEquiv P hτ hτP h2).toHomeomorph
  refine ⟨(E.trans h.equiv).trans (leviRadicalEquiv P hσ hP h2).toHomeomorph.symm, ?_, ?_⟩
  · intro p
    exact Subtype.ext (h.equiv_apply (E p))
  · intro p
    exact h.equiv_mem_level (E p)

open MeasureTheory

attribute [local instance] subgroupMeasurableSpace

private theorem measurePreserving_radicalHaar
    {G L : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [Group L] [TopologicalSpace L] [LocallyCompactSpace L] [NonarchimedeanGroup L]
    {B : BorelData G} {D : BorelData L} (x : B.WeylRepresentative) (y : D.WeylRepresentative)
    (E : D.intertwiningRadical y ≃ₜ* B.intertwiningRadical x)
    (h : ∀ u, (E u : G) ∈ B.level.subgroup ↔ (u : L) ∈ D.level.subgroup) :
    MeasurePreserving E (BorelData.radicalHaar y) (BorelData.radicalHaar x) := by
  have := locallyCompactSpace_of_isClosed (B.isClosed_intertwiningRadical x)
  let ν := (BorelData.radicalHaar y).map E
  have : ν.IsHaarMeasure := E.isHaarMeasure_map _
  have : ν.Regular := Measure.Regular.map E.toHomeomorph
  refine ⟨E.continuous.measurable, ?_⟩
  let A := {u : B.intertwiningRadical x | (u : G) ∈ B.level.subgroup}
  have hν : ν A = 1 := by
    have he : E ⁻¹' A = {u : D.intertwiningRadical y | (u : L) ∈ D.level.subgroup} :=
      Set.ext h
    unfold ν
    have hA : MeasurableSet A := measurableSet_level B.level
    have hE : Measurable E := E.continuous.measurable
    rw [Measure.map_apply hE hA, he]
    exact levelHaarOn_level _ _
  have hx : BorelData.radicalHaar x A = 1 := levelHaarOn_level _ _
  have he := Measure.isMulLeftInvariant_eq_smul_of_regular ν (BorelData.radicalHaar x)
  have hc : Measure.haarScalarFactor ν (BorelData.radicalHaar x) = 1 := by
    apply ENNReal.coe_injective
    have hv := congrArg (fun μ : Measure (B.intertwiningRadical x) => μ A) he
    simpa only [hν, Measure.smul_apply, hx, ENNReal.smul_def, smul_eq_mul, mul_one,
      ENNReal.coe_one] using hv.symm
  exact he.trans (by rw [hc, one_smul])

/-- The two compact open normalizations of Haar measure agree under inclusion. -/
theorem measurePreserving_leviRadicalEquiv :
    MeasurePreserving (leviRadicalEquiv P hσ hP h2)
      (BorelData.radicalHaar (C.leviPermRepresentative h2 P hσ hP))
      (BorelData.radicalHaar (C.permRepresentative hσ)) :=
  measurePreserving_radicalHaar _ _ _ (fun _ => Iff.rfl)

end Langlands.BaseChange.Unitary.SimilitudeModel
