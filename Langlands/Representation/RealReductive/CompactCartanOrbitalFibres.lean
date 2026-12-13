import Langlands.Representation.RealReductive.CompactCartanWeylSubgroup

/-! # The fibres of compact Cartan conjugation -/

noncomputable section

open Langlands.LinearLieGroup Langlands.QuotientIntegration Set

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

/-- The Cartan conjugation map in the linear realization of the maximal compact subgroup. -/
def compactCartanConjOrbit (hR : R.IsConnectedRealPoints) (hh : R.IsCompactCartan h) :
    LeftQuotient (R.compactCartanRange hh) × R.compactCartanRange hh → R.compactToUnits.range :=
  conjOrbitMap _ (R.isAbelianLieSubgroup_compactCartanRange hR hh).mul_comm

private def compactUnitsToZeroGroup : R.compactToUnits.range →* R.zeroGroup :=
  R.zeroGroupUnitsEquiv.symm.toMonoidHom.comp R.compactUnitsInclusion

private theorem compactUnitsToZeroGroup_equiv (k : R.maximalCompact) :
    R.compactUnitsToZeroGroup (R.compactUnitsEquiv k) =
      ⟨k, R.maximalCompact_le_zeroGroup k.property⟩ := by
  change R.zeroGroupUnitsEquiv.symm
    (R.zeroGroupUnitsEquiv ⟨k, R.maximalCompact_le_zeroGroup k.property⟩) = _
  exact R.zeroGroupUnitsEquiv.symm_apply_apply _

private theorem compactUnitsToZeroGroup_cartan (hh : R.IsCompactCartan h)
    (t : R.cartanSubgroup h) :
    R.compactUnitsToZeroGroup (R.compactCartanRangeEquiv hh t : R.compactToUnits.range) = t := by
  change R.zeroGroupUnitsEquiv.symm (R.zeroGroupUnitsEquiv (t : R.zeroGroup)) = _
  exact R.zeroGroupUnitsEquiv.symm_apply_apply _

private theorem compactUnitsToZeroGroup_mem_iff (hh : R.IsCompactCartan h)
    (x : R.compactToUnits.range) :
    R.compactUnitsToZeroGroup x ∈ R.cartanSubgroup h ↔ x ∈ R.compactCartanRange hh := by
  rw [← R.compactUnitsInclusion_mem_cartanRange_iff hh,
    ← R.zeroGroupUnitsEquiv_mem_cartanRangeSubgroup h]
  change R.zeroGroupUnitsEquiv (R.zeroGroupUnitsEquiv.symm (R.compactUnitsInclusion x)) ∈ _ ↔ _
  rw [R.zeroGroupUnitsEquiv.apply_symm_apply]

private def compactCartanQuotientMap (hh : R.IsCompactCartan h) :
    LeftQuotient (R.compactCartanRange hh) → LeftQuotient (R.cartanSubgroup h) :=
  Quotient.map' R.compactUnitsToZeroGroup fun x y hxy => by
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    rw [← map_inv, ← map_mul, R.compactUnitsToZeroGroup_mem_iff hh]
    exact hxy

private theorem compactCartanQuotientMap_injective (hh : R.IsCompactCartan h) :
    Function.Injective (R.compactCartanQuotientMap hh) := by
  intro q₁ q₂
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  intro hxy
  have he : QuotientGroup.rightRel (R.cartanSubgroup h)
      (R.compactUnitsToZeroGroup x) (R.compactUnitsToZeroGroup y) := Quotient.exact hxy
  rw [QuotientGroup.rightRel_apply, ← map_inv, ← map_mul, R.compactUnitsToZeroGroup_mem_iff hh] at he
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr he)

private def compactCartanOrbitDomainMap (hh : R.IsCompactCartan h) :
    LeftQuotient (R.compactCartanRange hh) × R.compactCartanRange hh →
      LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h :=
  Prod.map (R.compactCartanQuotientMap hh) (R.compactCartanRangeEquiv hh).symm

private theorem compactCartanConjOrbit_commutes (hR : R.IsConnectedRealPoints)
    (hh : R.IsCompactCartan h) (z : LeftQuotient (R.compactCartanRange hh) × R.compactCartanRange hh) :
    R.cartanConjOrbit hR hh.1 (R.compactCartanOrbitDomainMap hh z) =
      R.compactUnitsToZeroGroup (R.compactCartanConjOrbit hR hh z) := by
  obtain ⟨q, s⟩ := z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨t, rfl⟩ := (R.compactCartanRangeEquiv hh).surjective s
  change R.cartanConjOrbit hR hh.1 (Quotient.mk _ (R.compactUnitsToZeroGroup x),
      (R.compactCartanRangeEquiv hh).symm (R.compactCartanRangeEquiv hh t)) =
    R.compactUnitsToZeroGroup (x⁻¹ * (R.compactCartanRangeEquiv hh t : R.compactToUnits.range) * x)
  rw [ContinuousMulEquiv.symm_apply_apply, R.cartanConjOrbit_mk, map_mul, map_mul, map_inv,
    R.compactUnitsToZeroGroup_cartan]

private def compactCartanFibreMap (hR : R.IsConnectedRealPoints) (hh : R.IsCompactCartan h)
    (k : R.maximalCompact) :
    (R.compactCartanConjOrbit hR hh ⁻¹' {R.compactUnitsEquiv k}) →
      (R.cartanConjOrbit hR hh.1 ⁻¹' {⟨k, R.maximalCompact_le_zeroGroup k.property⟩}) :=
  fun z => ⟨R.compactCartanOrbitDomainMap hh z,
    show R.cartanConjOrbit hR hh.1 (R.compactCartanOrbitDomainMap hh z) = _ by
      rw [R.compactCartanConjOrbit_commutes hR hh, show R.compactCartanConjOrbit hR hh z = _ from
        z.property, R.compactUnitsToZeroGroup_equiv]⟩

private theorem compactCartanFibreMap_bijective (hR : R.IsConnectedRealPoints)
    (hh : R.IsCompactCartan h) (k : R.maximalCompact) (hk : R.IsRegular (k : G)) :
    Function.Bijective (R.compactCartanFibreMap hR hh k) := by
  constructor
  · intro a b hab
    have he := congrArg Subtype.val hab
    apply Subtype.ext
    exact Prod.ext (R.compactCartanQuotientMap_injective hh (congrArg Prod.fst he))
      ((R.compactCartanRangeEquiv hh).symm.injective (congrArg Prod.snd he))
  · rintro ⟨⟨q, t⟩, hqt⟩
    let k₀ : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
    change R.cartanConjOrbit hR hh.1 (q, t) = k₀ at hqt
    have ht : R.IsRegular (t : G) := (R.isRegular_cartanConjOrbit_iff hR hh.1 (q, t)).mp
      (hqt.symm ▸ hk)
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    rw [R.cartanConjOrbit_mk] at hqt
    have he : (g : G)⁻¹ * (t : G) * ((g : G)⁻¹)⁻¹ = (k : G) := by
      rw [inv_inv]
      exact congrArg Subtype.val hqt
    have hg : (g : G) ∈ R.maximalCompact := by
      apply R.maximalCompact.inv_mem_iff.mp
      exact R.mem_maximalCompact_of_conj_mem_of_fixedSubalgebra_le
        (R.cartanSubgroup_mem_maximalCompact_of_isCompactCartan hh t) k.property
        ((R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR ht hh.1 t.property) ▸ hh.2) he
    let j : R.maximalCompact := ⟨g, hg⟩
    let z := (leftQuotientMap (R.compactCartanRange hh) (R.compactUnitsEquiv j),
      R.compactCartanRangeEquiv hh t)
    have hz : R.compactCartanOrbitDomainMap hh z = (Quotient.mk _ g, t) := by
      change (leftQuotientMap _ (R.compactUnitsToZeroGroup (R.compactUnitsEquiv j)),
        (R.compactCartanRangeEquiv hh).symm (R.compactCartanRangeEquiv hh t)) = _
      rw [R.compactUnitsToZeroGroup_equiv, ContinuousMulEquiv.symm_apply_apply]
      rfl
    have hinj : Function.Injective R.compactUnitsToZeroGroup :=
      R.zeroGroupUnitsEquiv.symm.injective.comp fun _ _ he =>
        Subtype.ext (congrArg (Subtype.val : R.zeroGroupToUnits.range → Aˣ) he)
    have hv : R.compactCartanConjOrbit hR hh z = R.compactUnitsEquiv k := by
      apply hinj
      rw [← R.compactCartanConjOrbit_commutes hR hh, hz, R.compactUnitsToZeroGroup_equiv,
        R.cartanConjOrbit_mk, hqt]
    exact ⟨⟨z, hv⟩, Subtype.ext hz⟩

/-- On each compact conjugation fibre, regularity is equivalent to regularity of the Cartan coordinate. -/
theorem isRegular_compactCartanConjOrbit_iff (hR : R.IsConnectedRealPoints) (hh : R.IsCompactCartan h)
    (k : R.maximalCompact) (z : R.compactCartanConjOrbit hR hh ⁻¹' {R.compactUnitsEquiv k}) :
    R.IsRegular (k : G) ↔ R.IsRegular ((R.compactCartanRangeEquiv hh).symm z.val.2 : G) := by
  let x := R.compactCartanFibreMap hR hh k z
  have he : R.cartanConjOrbit hR hh.1 x = ⟨k, R.maximalCompact_le_zeroGroup k.property⟩ := x.property
  have hr := R.isRegular_cartanConjOrbit_iff hR hh.1 x.val
  rw [he] at hr
  exact hr

/-- Every compact conjugation fibre over a regular element is finite. -/
theorem finite_compactCartanConjOrbit_fibre (hR : R.IsConnectedRealPoints) (hh : R.IsCompactCartan h)
    (k : R.maximalCompact) (hk : R.IsRegular (k : G)) :
    Finite (R.compactCartanConjOrbit hR hh ⁻¹' {R.compactUnitsEquiv k}) := by
  let k₀ : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
  rcases isEmpty_or_nonempty (R.compactCartanConjOrbit hR hh ⁻¹' {R.compactUnitsEquiv k}) with
    hEmpty | ⟨⟨z⟩⟩
  · infer_instance
  let x := R.compactCartanFibreMap hR hh k z
  have hx : R.cartanConjOrbit hR hh.1 x = k₀ := x.property
  have hkr : k₀ ∈ R.cartanRegularConjugates h := by
    rw [← R.image_cartanConjOrbit_regular hR hh.1]
    refine ⟨x.val, ?_, hx⟩
    apply (R.isRegular_cartanConjOrbit_iff hR hh.1 x.val).mp
    rw [hx]
    exact hk
  have := (R.finite_natCard_cartanConjOrbit_fiber hR hh.1 hkr).1
  exact Finite.of_injective _ (R.compactCartanFibreMap_bijective hR hh k hk).1

/-- The ambient fibre sum of a weight supported on regular Cartan points restricts
to the fibre sum for conjugation in the compact subgroup. -/
theorem cartanFiberSum_eq_compact_finsum (hR : R.IsConnectedRealPoints) (hh : R.IsCompactCartan h)
    (b : A → ℝ) (hb : ∀ t : R.cartanSubgroup h, b (R.toUnits (t : G) : A) ≠ 0 → R.IsRegular (t : G))
    (k : R.maximalCompact) :
    R.cartanFiberSum hR hh.1 b ⟨k, R.maximalCompact_le_zeroGroup k.property⟩ =
      ∑ᶠ z : (R.compactCartanConjOrbit hR hh ⁻¹' {R.compactUnitsEquiv k}),
        b (((z.val.2 : R.compactToUnits.range) : Aˣ) : A) := by
  let k₀ : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
  have hw (s : R.compactCartanRange hh) :
      b (((s : R.compactToUnits.range) : Aˣ) : A) =
        b (R.toUnits ((R.compactCartanRangeEquiv hh).symm s : G) : A) := by
    obtain ⟨t, rfl⟩ := (R.compactCartanRangeEquiv hh).surjective s
    rw [ContinuousMulEquiv.symm_apply_apply]
    rfl
  by_cases hk : R.IsRegular (k : G)
  · symm
    exact finsum_eq_of_bijective (R.compactCartanFibreMap hR hh k)
      (R.compactCartanFibreMap_bijective hR hh k hk) fun z => hw z.val.2
  · have hzero (z : R.cartanConjOrbit hR hh.1 ⁻¹' {k₀}) :
        b (R.toUnits (z.val.2 : G) : A) = 0 := by
      by_contra hbz
      have he : R.cartanConjOrbit hR hh.1 z = k₀ := z.property
      have hr := (R.isRegular_cartanConjOrbit_iff hR hh.1 z).mpr (hb _ hbz)
      rw [he] at hr
      exact hk hr
    unfold cartanFiberSum
    rw [finsum_eq_zero_of_forall_eq_zero hzero]
    symm
    exact finsum_eq_zero_of_forall_eq_zero fun z =>
      (hw z.val.2).trans (hzero (R.compactCartanFibreMap hR hh k z))

end Langlands.RealReductive.RealReductiveGroup
