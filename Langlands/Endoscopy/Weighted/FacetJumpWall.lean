import Langlands.Geometry.Building.KPLieLatticePointSeparation
import Langlands.Geometry.Building.ApartmentZeroRootValue

/-! # Detecting a zero root value from a jump of Lie lattices -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} (L : P.LieFiltrationData)

/-- If an affine root vanishes, an element of its root group has value zero.
The defining noncontainment even lets us take this element outside the
product of the strictly positive part with the double root group. -/
theorem hasZeroRootValue_of_affineRoot_eq_zero {x : P.Apartment} {α : relativeRoots P.i}
    {ψ : P.affineRoots} (hlin : ψ.1.linear = rootForm P.i α) (hx : ψ.1 x = 0) :
    P.apartment.HasZeroRootValue x α.1 := by
  obtain ⟨β, hβ, hnot⟩ := ψ.2
  have he : β = α := (P.eq_affineRootDerivative ψ hβ).trans
    (P.eq_affineRootDerivative ψ hlin).symm
  subst β
  obtain ⟨u, hu, hnu⟩ := Set.not_subset.mp hnot
  rw [SetLike.mem_coe, KPApartmentData.mem_affineRootGroup_iff hlin x] at hu
  refine ⟨u, hu.1, ?_⟩
  suffices x.val α u = (↑(ψ.1 x) : WithTop ℝ) by rw [this, hx, WithTop.coe_zero]
  refine le_antisymm (le_of_not_gt fun hlt => hnu ?_) hu.2
  exact ⟨u, (KPApartmentData.mem_affineRootGroupPlus_iff hlin x).2 ⟨hu.1, hlt⟩,
    1, (doubleRootGroupPoints P.i α).one_mem, mul_one u⟩

/-- Without a zero value, every affine-root lattice contributing at depth zero
already occurs at a strictly positive depth. -/
theorem rootLie_le_plus_of_no_zero {x : P.Apartment} {α : relativeRoots P.i}
    (h : ¬ P.apartment.HasZeroRootValue x α.1) :
    L.rootLie x α 0 ≤ L.lieFiltrationPlus x 0 := by
  refine iSup₂_le fun ψ hψ => iSup_le fun hs => ?_
  have hpos : 0 < ψ.1 x := lt_of_le_of_ne hs fun he =>
    h (hasZeroRootValue_of_affineRoot_eq_zero hψ he.symm)
  let t : NNReal := ⟨ψ.1 x, hpos.le⟩
  exact (L.affineRootLie_le_lieFiltration (x := x) (r := t) ψ le_rfl).trans
    (L.lieFiltration_le_lieFiltrationPlus x (show 0 < t from hpos))

/-- A rational-depth jump excludes the full union at positive real depths. -/
theorem not_mem_plus_of_no_pos_rat {x : P.Apartment} {X : GenericLie 𝒪[F] G}
    (h : ∀ d : ℚ, 0 < d → X ∉ L.lieFiltrationReal x (d : ℝ)) :
    X ∉ L.lieFiltrationPlus x 0 := by
  have : Nonempty {s : NNReal // 0 < s} := ⟨⟨1, one_pos⟩⟩
  rw [lieFiltrationPlus, iSup_subtype', Submodule.mem_iSup_of_directed]
  · rintro ⟨s, hs⟩
    obtain ⟨q, hq, hqs⟩ := exists_rat_btwn (show (0 : ℝ) < s.1 from s.2)
    apply h q (by exact_mod_cast hq)
    let t : NNReal := ⟨q, hq.le⟩
    change X ∈ L.lieFiltrationReal x (t : ℝ)
    rw [L.lieFiltrationReal_coe]
    exact L.lieFiltration_antitone x (show t ≤ s.1 from hqs.le) hs
  · intro s t
    exact ⟨⟨min s.1 t.1, lt_min s.2 t.2⟩, L.lieFiltration_antitone x (min_le_left _ _),
      L.lieFiltration_antitone x (min_le_right _ _)⟩

/-- A weight vector of depth exactly zero detects a wall on the same root ray.
In a nonreduced system either member of the pair can define the wall. -/
theorem exists_zero_root_of_jump (hP : P.SatisfiesApartmentAxioms) (x : P.Apartment)
    {α : characterLattice P.S} (hα : α ∈ relativeRoots P.i) {X : GenericLie 𝒪[F] G}
    (hw : GenericLie.equiv 𝒪[F] G X ∈ weightSpace P.i α)
    (hX : X ∈ L.lieFiltrationReal x 0)
    (hpos : ∀ d : ℚ, 0 < d → X ∉ L.lieFiltrationReal x (d : ℝ)) :
    ∃ a ∈ RelativeRoot.indivisibleRoots P.i, (α = a ∨ α = 2 • a) ∧
      (P.apartment.HasZeroRootValue x a ∨ P.apartment.HasZeroRootValue x (2 • a)) := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hT : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨ν, -, hν⟩ := RelativeRoot.exists_genericCocharacter_pairing_pos P.i hT hα.1
  obtain ⟨a, ha, hpair⟩ := P.apartment.exists_indivisiblePositiveRoot_eq_or_double
    hP.isAffineRootSystem_extendedAffineRoots hP.derivativeRoots_extendedAffineRoots ν
    ⟨hα, hν⟩
  refine ⟨a, ha.1, hpair, ?_⟩
  have hx : X ∈ L.lieFiltration x 0 := by
    rw [← L.lieFiltrationReal_coe, NNReal.coe_zero]
    exact hX
  have hm : α ∈ ({a, 2 • a} : Set (characterLattice P.S)) := hpair
  have hi : weightSpace P.i α ≤ ⨆ χ ∈ ({a, 2 • a} : Set (characterLattice P.S)),
      weightSpace P.i χ := le_iSup₂ (f := fun χ (_ : χ ∈ ({a, 2 • a} : Set (characterLattice P.S))) =>
        weightSpace P.i χ) α hm
  have hb := L.mem_rootBlockLie_of_mem_lieFiltration hP x ha.1 0 hx (hi hw)
  by_contra h
  apply L.not_mem_plus_of_no_pos_rat hpos
  have hle : L.rootBlockLie x ⟨a, ha.1.1⟩ 0 ≤ L.lieFiltrationPlus x 0 := by
    refine sup_le (L.rootLie_le_plus_of_no_zero (fun h₁ => h (.inl h₁)))
      (iSup₂_le fun β hβ => L.rootLie_le_plus_of_no_zero fun h₂ => h (.inr ?_))
    exact hβ ▸ h₂
  exact hle hb

end Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
