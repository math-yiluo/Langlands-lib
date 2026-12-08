import Langlands.AlgebraicGeometry.PointTopology.HProjectivePointCompactness
import Langlands.Cohomology.ArtinComparison.LocallyFreeUnderPullback
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticStalkGeneration
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Coherent
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Characterization
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Support
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian

/-! # From generation at stalks to a finite locally free algebraic source -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open Stacks.Ample Stacks.AmpleProjectiveImmersion

namespace Langlands.Cohomology.ArtinComparison

local notation "P" n => complexProjectiveSpace n complexBasePoint

set_option backward.isDefEq.respectTransparency false in
private theorem isOpen_surjective_stalkMap {X : TopCat.{0}} {R : X.Sheaf RingCat.{0}}
    {M N : SheafOfModules.{0} R} (f : M ⟶ N) (hN : N.IsFiniteType) :
    IsOpen {x : X | Function.Surjective (SheafOfModules.stalkMap R x f).hom} := by
  let : N.IsFiniteType := hN
  let : (cokernel f).IsFiniteType := Stacks.SheafOfModules.isFiniteType_of_epi' (cokernel.π f)
  convert (SheafOfModules.isClosed_supp (cokernel f)).isOpen_compl using 1
  ext x
  let T := SheafOfModules.stalkFunctor R x
  change Function.Surjective (T.map f) ↔ x ∉ _root_.SheafOfModules.supp (cokernel f)
  have hzero : (x ∉ _root_.SheafOfModules.supp (cokernel f)) ↔ IsZero (T.obj (cokernel f)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    change (¬ ∃ a : T.obj (cokernel f), a ≠ 0) ↔ Subsingleton (T.obj (cokernel f))
    simp only [not_exists, not_not]
    exact ⟨fun h ↦ ⟨fun a b ↦ (h a).trans (h b).symm⟩, fun h a ↦ h.elim a 0⟩
  rw [hzero, ← ModuleCat.epi_iff_surjective]
  let e := PreservesCokernel.iso T f
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let := h
    exact (isZero_cokernel_of_epi (T.map f)).of_iso e
  · exact Abelian.epi_of_cokernel_π_eq_zero _ ((h.of_iso e.symm).eq_of_tgt _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem isFiniteLocallyFreeModule_coproduct {X : TopCat.{0}} {R : X.Sheaf RingCat.{0}}
    {I : Type} [Finite I] (M : I → SheafOfModules.{0} R)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) : IsFiniteLocallyFreeModule (∐ M) := by
  intro x
  choose U hx d hb using fun i ↦ hM i x
  let V : Opens X := ⨅ i, U i
  have hxV : x ∈ V := by
    change x ∈ ((⨅ i, U i : Opens X) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hx
  let G := SheafOfModules.overFunctor R V
  have : G.Additive := ⟨by intros; ext; rfl⟩
  let b (i : I) :=
    let j : V ⟶ U i := homOfLE (iInf_le U i)
    let H := SheafOfModules.overMap R j
    SheafOfModules.mapFreeIso H (Fin (d i)) (SheafOfModules.overMapUnitIso j).symm ≪≫
      H.mapIso (hb i).some ≪≫ (SheafOfModules.overFunctorMap R j).app (M i)
  let J := Σ i : I, Fin (d i)
  let F := SheafOfModules.freeFunctor (R := R.over V)
  let e : (∐ fun i ↦ F.obj (Fin (d i))) ≅ F.obj J :=
    (PreservesCoproduct.iso F _).symm ≪≫ F.mapIso (Types.coproductIso (fun i ↦ Fin (d i)))
  let k := (Finite.equivFin J)
  refine ⟨V, hxV, Nat.card J, ⟨?_⟩⟩
  exact F.mapIso k.symm.toIso ≪≫ e.symm ≪≫ Sigma.mapIso b ≪≫ (PreservesCoproduct.iso G M).symm

set_option backward.isDefEq.respectTransparency false in
private theorem isFiniteLocallyFreeModule_of_invertible {X : Scheme.{0}} (L : X.Modules)
    [IsInvertibleModule X L] : IsFiniteLocallyFreeModule L := by
  have h := (Stacks.SheafOfModules.isInvertible_iff_isFiniteLocallyFreeOfRank_one_algebraicGeometry
    (X := X.toLocallyRingedSpace.toRingedSpace) L).mp (inferInstance : IsInvertibleModule X L)
  obtain ⟨q, hq, hr⟩ := h.exists_isFiniteLocallyFreeOfRankData
  have hc := (Opens.coversTop_iff X q.X).mp q.coversTop
  intro x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, q.X i from hc.symm ▸ Set.mem_univ x)
  have := hq.isIso i
  exact ⟨q.X i, hi, 1, ⟨(SheafOfModules.freeFunctor (R := X.ringCatSheaf.over (q.X i))).mapIso
    (hr i).some.symm.toIso ≪≫ asIso (q.generators i).π⟩⟩

/-- Pointwise generation by copies of algebraic twists suffices for the quotient theorem. -/
def ProjectiveSpaceAnalyticCoherentQuotientReductionStatement : Prop :=
  ProjectiveSpaceAnalyticStalkGenerationStatement → ProjectiveSpaceAnalyticCoherentQuotientStatement

set_option backward.isDefEq.respectTransparency false in
/-- A finite family of stalkwise generating maps supplies one epimorphism from the analytification
of the direct sum of their sources. -/
theorem projectiveSpaceAnalyticCoherentQuotientReduction :
    ProjectiveSpaceAnalyticCoherentQuotientReductionStatement := by
  classical
  intro h n F hF
  choose m r p hp using h n F hF
  let E (x : complexPoints (P n)) := complexProjectiveTwistSum n (-(m x : ℤ)) (r x)
  let U (x : complexPoints (P n)) := {y | Function.Surjective
    (SheafOfModules.stalkMap (complexHolomorphicRings (P n)) y (p x)).hom}
  let e := Stacks.ProjectiveCohomology.projModelIso ℂ n
  have he : e.hom ≫ (P n).hom = Langlands.AlgebraicGeometry.projectiveSpaceToSpec ℂ n := by
    rw [show (P n).hom = projectiveSpaceOver n complexBasePoint.left ↘ complexBasePoint.left by
      simp [complexProjectiveSpace]]
    exact Stacks.ProjectiveCohomology.projModelIso_hom_structureMorphism ℂ n
  have hP : Langlands.AlgebraicGeometry.IsHProjective (P n).hom :=
    ⟨n, e.inv, inferInstance, by rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]⟩
  let : CompactSpace (complexPoints (P n)) :=
    compactSpace_schemePointTopology_of_isHProjective ℂ ℂ (P n) hP
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun x ↦ isOpen_surjective_stalkMap (p x) hF.isFiniteType)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hp x⟩)
  let D (i : s) : SheafOfModules (P n).left.ringCatSheaf := E i
  let A := complexModuleAnalytification (P n)
  let : A.IsLeftAdjoint := (complexModuleAnalytificationAdjunction (P n)).isLeftAdjoint
  let c := isColimitOfHasCoproductOfPreservesColimit A D
  let g : A.obj (∐ D) ⟶ F := Cofan.IsColimit.desc c (fun i ↦ p i)
  refine ⟨∐ D, g, isFiniteLocallyFreeModule_coproduct D ?_, ?_⟩
  · intro i
    exact isFiniteLocallyFreeModule_coproduct _ (fun _ ↦ isFiniteLocallyFreeModule_of_invertible _)
  · apply (SheafOfModules.epi_iff_surjective_stalkMap g).2
    intro x t
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
    let i : s := ⟨y, hys⟩
    obtain ⟨z, hz⟩ := (show Function.Surjective
      (SheafOfModules.stalkMap (complexHolomorphicRings (P n)) x (p i)).hom from hxy) t
    let T := SheafOfModules.stalkFunctor (complexHolomorphicRings (P n)) x
    have hi : A.map (Sigma.ι D i) ≫ g = p i := Cofan.IsColimit.fac c (fun i ↦ p i) i
    refine ⟨(T.map (A.map (Sigma.ι D i))) z, ?_⟩
    change (T.map (A.map (Sigma.ι D i)) ≫ T.map g) z = t
    rw [← T.map_comp, hi]
    exact hz

end Langlands.Cohomology.ArtinComparison
