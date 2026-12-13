import Langlands.Representation.RealReductive.EllipticCompactDiscriminant
import Langlands.Representation.RealReductive.CartanConjugationSections

/-! # The fibres of elliptic Cartan conjugation in the compact subgroup -/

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
def ellipticConjOrbit (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    LeftQuotient (R.ellipticRange hR hh) × R.ellipticRange hR hh → R.compactToUnits.range :=
  conjOrbitMap _ (R.isAbelianLieSubgroup_ellipticRange hR hh).mul_comm

private def linearCompactInZero : R.compactToUnits.range →* R.zeroGroup :=
  R.zeroGroupUnitsEquiv.symm.toMonoidHom.comp R.compactUnitsInclusion

private theorem linearCompactInZero_equiv (k : R.maximalCompact) :
    R.linearCompactInZero (R.compactUnitsEquiv k) =
      ⟨k, R.maximalCompact_le_zeroGroup k.property⟩ := by
  change R.zeroGroupUnitsEquiv.symm
    (R.zeroGroupUnitsEquiv ⟨k, R.maximalCompact_le_zeroGroup k.property⟩) = _
  exact R.zeroGroupUnitsEquiv.symm_apply_apply _

private theorem linearCompactInZero_cartan (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    (t : R.cartanSubgroup h) :
    R.linearCompactInZero (R.ellipticRangeEquiv hR hh t : R.compactToUnits.range) = t := by
  change R.zeroGroupUnitsEquiv.symm (R.zeroGroupUnitsEquiv (t : R.zeroGroup)) = _
  exact R.zeroGroupUnitsEquiv.symm_apply_apply _

private theorem linearCompactInZero_mem_iff (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    (x : R.compactToUnits.range) :
    R.linearCompactInZero x ∈ R.cartanSubgroup h ↔ x ∈ R.ellipticRange hR hh := by
  rw [← R.compactUnitsInclusion_mem_elliptic_iff hR hh,
    ← R.zeroGroupUnitsEquiv_mem_cartanRangeSubgroup h]
  change R.zeroGroupUnitsEquiv (R.zeroGroupUnitsEquiv.symm (R.compactUnitsInclusion x)) ∈ _ ↔ _
  rw [R.zeroGroupUnitsEquiv.apply_symm_apply]

private def ellipticQuotientMap (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    LeftQuotient (R.ellipticRange hR hh) → LeftQuotient (R.cartanSubgroup h) :=
  Quotient.map' R.linearCompactInZero fun x y hxy => by
    rw [QuotientGroup.rightRel_apply] at hxy ⊢
    rw [← map_inv, ← map_mul, R.linearCompactInZero_mem_iff hR hh]
    exact hxy

private theorem ellipticQuotientMap_injective (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    Function.Injective (R.ellipticQuotientMap hR hh) := by
  intro q₁ q₂
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  intro hxy
  have he : QuotientGroup.rightRel (R.cartanSubgroup h)
      (R.linearCompactInZero x) (R.linearCompactInZero y) := Quotient.exact hxy
  rw [QuotientGroup.rightRel_apply, ← map_inv, ← map_mul, R.linearCompactInZero_mem_iff hR hh] at he
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr he)

private def ellipticOrbitDomainMap (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    LeftQuotient (R.ellipticRange hR hh) × R.ellipticRange hR hh →
      LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h :=
  Prod.map (R.ellipticQuotientMap hR hh) (R.ellipticRangeEquiv hR hh).symm

private theorem ellipticConjOrbit_commutes (hR : R.IsConnectedRealPoints)
    (hh : R.IsEllipticCartan h) (z : LeftQuotient (R.ellipticRange hR hh) × R.ellipticRange hR hh) :
    R.cartanConjOrbit hR hh.1.1 (R.ellipticOrbitDomainMap hR hh z) =
      R.linearCompactInZero (R.ellipticConjOrbit hR hh z) := by
  obtain ⟨q, s⟩ := z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨t, rfl⟩ := (R.ellipticRangeEquiv hR hh).surjective s
  change R.cartanConjOrbit hR hh.1.1 (Quotient.mk _ (R.linearCompactInZero x),
      (R.ellipticRangeEquiv hR hh).symm (R.ellipticRangeEquiv hR hh t)) =
    R.linearCompactInZero (x⁻¹ * (R.ellipticRangeEquiv hR hh t : R.compactToUnits.range) * x)
  rw [ContinuousMulEquiv.symm_apply_apply, R.cartanConjOrbit_mk, map_mul, map_mul, map_inv,
    R.linearCompactInZero_cartan]

private def ellipticFibreMap (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    (k : R.maximalCompact) :
    (R.ellipticConjOrbit hR hh ⁻¹' {R.compactUnitsEquiv k}) →
      (R.cartanConjOrbit hR hh.1.1 ⁻¹' {⟨k, R.maximalCompact_le_zeroGroup k.property⟩}) :=
  fun z => ⟨R.ellipticOrbitDomainMap hR hh z,
    show R.cartanConjOrbit hR hh.1.1 (R.ellipticOrbitDomainMap hR hh z) = _ by
      rw [R.ellipticConjOrbit_commutes hR hh, show R.ellipticConjOrbit hR hh z = _ from
        z.property, R.linearCompactInZero_equiv]⟩

/-- The compact regular fibres embed in the full conjugation fibres. -/
theorem ellipticFibre_bound (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    (y : R.compactToUnits.range) :
    let S := {z : LeftQuotient (R.ellipticRange hR hh) × R.ellipticRange hR hh |
      R.IsRegular ((R.ellipticRangeEquiv hR hh).symm z.2 : G)}
    let F := {z : S // R.ellipticConjOrbit hR hh z.val = y}
    Finite F ∧ Nat.card F ≤ Nat.card (R.cartanWeylGroup h) := by
  obtain ⟨k, rfl⟩ := R.compactUnitsEquiv.surjective y
  intro S F
  rcases isEmpty_or_nonempty F with hE | ⟨⟨z⟩⟩
  · exact ⟨inferInstance, by simp⟩
  let k₀ : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
  let B := R.cartanConjOrbit hR hh.1.1 ⁻¹' {k₀}
  let j : F → B := fun w => R.ellipticFibreMap hR hh k ⟨w.val,w.property⟩
  have hkr : k₀ ∈ R.cartanRegularConjugates h := by
    rw [← R.image_cartanConjOrbit_regular hR hh.1.1]
    exact ⟨(j z).val, z.val.property, (j z).property⟩
  obtain ⟨hF,hc⟩ := R.finite_natCard_cartanConjOrbit_fiber hR hh.1.1 hkr
  have hinj : Function.Injective j := by
    intro a b hab
    have he := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext (Prod.ext (R.ellipticQuotientMap_injective hR hh (congrArg Prod.fst he))
      ((R.ellipticRangeEquiv hR hh).symm.injective (congrArg Prod.snd he))))
  exact ⟨Finite.of_injective j hinj, (Nat.card_le_card_of_injective j hinj).trans hc.le⟩

end Langlands.RealReductive.RealReductiveGroup
