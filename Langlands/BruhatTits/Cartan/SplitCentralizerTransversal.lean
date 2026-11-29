import Langlands.BruhatTits.Cartan.ParahoricDominantQuotient
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.IntegralModel.SemilinearPoints
import Langlands.GroupScheme.Reductive.GeneralLinearMaximal
import Langlands.Representation.Plancherel.RenardDominantValuation
import Langlands.Representation.Plancherel.RenardRepresentativeData
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The singleton Cartan transversal for a split maximal torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.Plancherel Langlands.Plancherel.RenardCartan

namespace Langlands.BruhatTits.Cartan

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (B : ParahoricBuildingData G)

private theorem centralizerRepresentedByMaximalTorus (hmax : IsMaximalTorus B.i) :
    (torusCentralizer B.i).IsRepresentedBy B.i := by
  have : Mono B.i.hom.hom.left := B.isMaximalSplitTorus.isSplitSubtorus.mono
  exact ⟨Over.mono_of_mono_left _,
    (maximalTorusCentralizer F G B.isConnectedReductive B.S B.i hmax).symm⟩

/-- When the apartment torus is maximal, it is an actual presentation of the
same centralizer. The isomorphism compares these two group schemes over `F`. -/
def splitCentralizerIso (hmax : IsMaximalTorus B.i) : B.S.toGrp ≅ B.centralizer.Z :=
  (centralizerRepresentedByMaximalTorus B hmax).isoOfIsRepresentedBy
    B.centralizer.isRepresentedBy

@[simp] theorem splitCentralizerIso_hom (hmax : IsMaximalTorus B.i) :
    (splitCentralizerIso B hmax).hom = B.centralizer.s :=
  B.centralizer.isRepresentedBy.hom_ext
    (((centralizerRepresentedByMaximalTorus B hmax).isoOfIsRepresentedBy_hom_comp
      B.centralizer.isRepresentedBy).trans B.centralizer.comp_eq.symm)

/-- This torus supplies the entire actual valuation image of the centralizer. -/
theorem splitValuationImage_top_of_isMaximalTorus (hmax : IsMaximalTorus B.i) :
    splitValuationImage B.centralizer.s = ⊤ := by
  let e := splitCentralizerIso B hmax
  apply top_unique
  intro v _
  obtain ⟨z, hz⟩ := v.property
  refine ⟨rationalPoints.map e.inv z, Subtype.ext ?_⟩
  change rationalCharacterValuation _ (rationalPoints.map B.centralizer.s _) = _
  rw [← splitCentralizerIso_hom B hmax, rationalPoints.map_iso_inv_hom]
  exact hz

/-- The identity represents the sole lattice class and the chamber cut is the
positive uniformizer set. No genericity requirement is needed for this comparison. -/
theorem chamberCompatibleSingleton_of_isMaximalTorus (hmax : IsMaximalTorus B.i)
    (ν : cocharacterLattice B.S) :
    IsChamberCompatibleTransversal B.centralizer.s (positiveRelativeRoots B.i ν)
      (parahoricDominantSet B ν) ({1} : Set (rationalPoints B.centralizer.Z)) := by
  have hfull := splitValuationImage_top_of_isMaximalTorus B hmax
  have : Subsingleton (rationalCharacterValuationImage B.centralizer.Z ⧸
      splitValuationImage B.centralizer.s) := by
    rw [hfull]
    exact QuotientGroup.subsingleton_quotient_top
  refine ⟨⟨Set.finite_singleton _, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · intro a b _
    exact Subtype.ext
      ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)
  · intro q
    exact ⟨⟨1, Set.mem_singleton _⟩, Subsingleton.elim _ q⟩
  · apply Set.singleton_subset_iff.mpr
    change ∀ α ∈ positiveRelativeRoots B.i ν,
      0 ≤ RealTorusSpace.eval B.S α (centralizerValuation B.centralizer.s
        B.centralizer.bijective (1 : rationalPoints B.centralizer.Z)).toAdd
    intro α _
    simp
  · simpa only [tildeC0Plus, tildeC0, Set.singleton_one, mul_one] using
      (C0Plus_eq_inter_dominant B.centralizer.s B.centralizer.bijective B.i ν).symm

/-- The concrete diagonal torus of `GL_N` satisfies the maximal-torus
hypothesis, including when the apartment data present that torus by equality. -/
theorem generalLinear_chamberCompatibleSingleton (N : ℕ)
    [IsAffineHom (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)).X.hom]
    (D : ParahoricBuildingData (GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)))
    (hS : D.S = splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin N)))
    (hi : HEq D.i (GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)))
    (ν : cocharacterLattice D.S) :
    IsChamberCompatibleTransversal D.centralizer.s (positiveRelativeRoots D.i ν)
      (parahoricDominantSet D ν) ({1} : Set (rationalPoints D.centralizer.Z)) := by
  have hmax {S : CommGroupScheme (Spec (CommRingCat.of F))}
      {i : S.toGrp ⟶ GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)}
      (hS' : S = splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin N)))
      (hi' : HEq i (GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F))) :
      IsMaximalTorus i := by
    subst S
    obtain rfl := eq_of_heq hi'
    exact GeneralLinear.isMaximalTorus_diagonalTorus F
  exact chamberCompatibleSingleton_of_isMaximalTorus D (hmax hS hi) ν

end Langlands.BruhatTits.Cartan
