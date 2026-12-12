import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.Rational.ParabolicCocharacterConjugacy
import Langlands.GroupScheme.Rational.QuasiSplitCentralizerTorus
import Langlands.GroupScheme.Rational.RationalCocharacterRealization
import Langlands.GroupScheme.Rational.RelativeRootNegationProof
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Reductive.StarActionQuasiSplitRoots

/-! # The root coordinates of a geometric Borel over a local field -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
local instance : Smooth M.group.X.hom := M.reductive.smooth

/-- The given split torus as a subgroup of the Borel. -/
abbrev borelSplitInclusion : D.split.toGrp ⟶ M.borel :=
  D.splitToTorus ≫ M.torusToBorel

/-- The given split torus as a subgroup of the reductive group. -/
abbrev splitInclusion : D.split.toGrp ⟶ M.group :=
  D.borelSplitInclusion ≫ M.borelMap

theorem isMaximalSplitTorus_splitInclusion : IsMaximalSplitTorus D.splitInclusion := by
  simpa only [splitInclusion, borelSplitInclusion, Category.assoc] using D.maximalSplit

theorem isSplitTorus_split : IsSplitTorus D.split.toGrp := D.maximalSplit.1.1

/-- Pairing with the specified split cocharacters identifies characters with all integral
functionals on the coordinate lattice. -/
def characterCoordinates : characterLattice D.split ≃+ (T.Lattice →+ ℤ) := by
  letI := D.isSplitTorus_split.isPerfPair_latticePairing
  let p := (latticePairing D.split).toPerfPair
  let f : characterLattice D.split →+ (T.Lattice →+ ℤ) :=
    { toFun := fun α => (p α).toAddMonoidHom.comp D.lattice.symm.toAddMonoidHom
      map_zero' := by
        apply AddMonoidHom.ext
        intro τ
        change p 0 (D.lattice.symm τ) = 0
        rw [p.map_zero, LinearMap.zero_apply]
      map_add' := by
        intro α β
        apply AddMonoidHom.ext
        intro τ
        change p (α + β) (D.lattice.symm τ) =
          p α (D.lattice.symm τ) + p β (D.lattice.symm τ)
        rw [p.map_add, LinearMap.add_apply] }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro α β h
    apply p.injective
    apply LinearMap.ext
    intro ν
    change (f α : T.Lattice →+ ℤ) = f β at h
    have hh := DFunLike.congr_fun h (D.lattice ν)
    change p α (D.lattice.symm (D.lattice ν)) = p β (D.lattice.symm (D.lattice ν)) at hh
    simpa only [AddEquiv.symm_apply_apply] using hh
  · intro a
    obtain ⟨α, hα⟩ := p.surjective (a.comp D.lattice.toAddMonoidHom).toIntLinearMap
    refine ⟨α, ?_⟩
    apply AddMonoidHom.ext
    intro τ
    change p α (D.lattice.symm τ) = a τ
    rw [hα]
    exact congrArg a (D.lattice.apply_symm_apply τ)

@[simp] theorem characterCoordinates_apply (α : characterLattice D.split) (τ : T.Lattice) :
    D.characterCoordinates α τ = latticePairing D.split α (D.lattice.symm τ) := rfl

@[simp] theorem characterCoordinates_positiveRoots (i : Fin R.count) :
    D.characterCoordinates (D.positiveRoots i) = R.root i := by
  apply AddMonoidHom.ext
  intro τ
  rw [characterCoordinates_apply, ← D.pairing, D.lattice.apply_symm_apply]

/-- A cocharacter of the specified split torus presents the Borel and pairs nontrivially with
every ambient relative root. -/
theorem exists_borelCocharacter :
    ∃ ν : cocharacterLattice D.split, IsGenericCocharacter D.splitInclusion ν ∧
      (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
        M.borelMap := by
  let b := M.borelMap
  let a := D.splitInclusion
  have hB := M.isBorelPair.1
  let : Smooth M.borel.X.hom := hB.1.smooth
  let : ConnectedSpace M.borel.X.left := hB.1.connectedSpace
  let : IsClosedImmersion b.hom.hom.left := hB.1.isClosedSubgroup
  let : Mono b.hom.hom := Over.mono_of_mono_left _
  obtain ⟨χ, hχ⟩ := (parabolicDynamic k M.group M.reductive M.borel b
    hB.1.isClosedSubgroup).mp hB.isParabolicSubgroup
  have hrep : (Dynamic.parabolic χ).IsRepresentedBy b := ⟨inferInstance, hχ⟩
  let χB := hrep.factorHom χ (Dynamic.range_le_parabolic χ)
  have hχB : χB ≫ b = χ := hrep.factorHom_comp _ _
  have haB : IsMaximalSplitTorus D.borelSplitInclusion :=
    IsMaximalSplitTorus.of_comp hB.1.isClosedSubgroup D.isMaximalSplitTorus_splitInclusion
  obtain ⟨g, ν, hν⟩ :=
    exists_innerIso_comp_eq_cocharacter smoothMaximalSplitTorusConjugacy haB χB
  have hg : g ≫ b.hom.hom ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)) := by
    rw [← hχ]
    exact SubgroupFunctor.mem_range.mpr ⟨g, rfl⟩
  have hconj : χ ≫ (M.group.innerIso (g ≫ b.hom.hom)).hom =
      CommGroupScheme.groupHom ν ≫ a := by
    rw [← hχB, Category.assoc, comp_innerIso_hom_comp, ← Category.assoc, hν, Category.assoc]
  have hp := DynamicLeviConjugacy.parabolic_comp_innerIso_eq χ hg
  rw [hconj] at hp
  have hparabolic : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ a)).IsRepresentedBy b :=
    ⟨inferInstance, hχ.trans hp.symm⟩
  let C := torusCentralizerTorusDataOfSolvableContainment dynamicCentralizerReductive
    M.reductive isSplitTorus_gm (CommGroupScheme.groupHom ν ≫ a) b hB.1.isClosedSubgroup
      hB.1.isSolvableGroupScheme (by
        rw [torusCentralizer_gm_eq_dynamicCentralizer, hparabolic.2]
        exact Dynamic.centralizer_le_parabolic _)
  have hc : SubgroupFunctor.range C.inclusion =
      Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ a) :=
    C.represents.2.trans (torusCentralizer_gm_eq_dynamicCentralizer _)
  have hle := torusCentralizer_le_dynamicCentralizer a (CommGroupScheme.groupHom ν)
  have haC : SubgroupFunctor.range a ≤ SubgroupFunctor.range C.inclusion := by
    rw [hc]
    exact (range_le_torusCentralizer a).trans hle
  refine ⟨ν, RationalCocharacter.isGenericCocharacter_of_centralizer_eq_torusCentralizer
    D.isSplitTorus_split a ν (le_antisymm ?_ hle), hparabolic⟩
  rw [← hc]
  intro U x hx V f t
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp (haC V (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩))
  change Commute (f ≫ y ≫ C.inclusion.hom.hom) (t ≫ a.hom.hom)
  rw [← Category.assoc, ← hz]
  change ((f ≫ y) ≫ C.inclusion.hom.hom) * (z ≫ C.inclusion.hom.hom) =
    (z ≫ C.inclusion.hom.hom) * ((f ≫ y) ≫ C.inclusion.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm (f ≫ y) z]

/-- The Borel weights are the positive ambient roots for a presenting cocharacter. -/
theorem mem_borelSplitRoots_iff (ν : cocharacterLattice D.split)
    (hν : IsGenericCocharacter D.splitInclusion ν)
    (hB : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) (α : characterLattice D.split) :
    α ∈ relativeRoots D.borelSplitInclusion ↔
      α ∈ relativeRoots D.splitInclusion ∧ 0 < latticePairing D.split α ν :=
  StarActionQuasiSplit.mem_roots_iff_of_isRepresentedBy_parabolic
    D.isSplitTorus_split M.borelMap D.borelSplitInclusion ν hB hν α

/-- Every ambient relative root or its negative occurs in the Borel. -/
theorem mem_borelSplitRoots_or_neg {α : characterLattice D.split}
    (hα : α ∈ relativeRoots D.splitInclusion) :
    α ∈ relativeRoots D.borelSplitInclusion ∨ -α ∈ relativeRoots D.borelSplitInclusion := by
  obtain ⟨ν, hν, hB⟩ := D.exists_borelCocharacter
  rcases lt_or_gt_of_ne (hν α hα) with hlt | hgt
  · right
    apply (D.mem_borelSplitRoots_iff ν hν hB (-α)).mpr
    refine ⟨relativeRootNegation k M.group M.reductive D.split D.splitInclusion
        D.isMaximalSplitTorus_splitInclusion α hα, ?_⟩
    rw [map_neg, LinearMap.neg_apply]
    omega
  · exact Or.inl ((D.mem_borelSplitRoots_iff ν hν hB α).mpr ⟨hα, hgt⟩)

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel
