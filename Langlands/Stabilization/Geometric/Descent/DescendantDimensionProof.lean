import Langlands.Stabilization.Geometric.Descent.DescendantDimension
import Langlands.Stabilization.Geometric.Descent.PairLevels
import Langlands.Endoscopy.Global.DerivedDimensionReductionProof
import Langlands.GroupScheme.Adjoint.SecondCenterReductive
import Langlands.GroupScheme.Reductive.CentralDerivedProductProof
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion

/-! # A strict drop in derived dimension for noncentral descent -/

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F]

/-- A section of a connected reductive group that centralizes its derived
subgroup on every test scheme is central. -/
theorem centralSection_of_derivedSubgroup_le {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {s : rationalPoints G}
    (hs : derivedSubgroup G ≤ G.pointCentralizer s) : CentralSection s := by
  have := hG.isAffineHom
  obtain ⟨Z, D, z, d, hZ, -, -, -, hz, hd, hepi⟩ := reductiveCentralDerivedProduct F G hG
  have hD : ∀ (Y : Over (Spec (CommRingCat.of F))) (x : Y ⟶ D.X) (a : Y ⟶ 𝟙_ _),
      Commute (x ≫ d.hom.hom) (a ≫ s) := by
    intro Y x a
    rw [toUnit_unique a (toUnit Y)]
    apply (mem_pointCentralizer G s _).mp
    apply hs Y
    rw [← hd.2]
    exact ⟨x, rfl⟩
  have h := SecondCenter.commute_of_epi_subgroupProductMap z d hz hd hD
  intro T a g
  change T ⟶ 𝟙_ (Over (Spec (CommRingCat.of F))) at a
  have h' := SecondCenter.commute_comp (lift g a) h
  rw [lift_fst, ← Category.assoc, lift_snd] at h'
  exact h'.symm

variable [NumberField F]

/-- A reductive component embedded as a closed subgroup of the centralizer
of a noncentral rational section has strictly smaller derived dimension. -/
theorem derivedDimension_lt_of_centralizing {B C : Component F} (j : B.G ⟶ C.G)
    (hj : IsClosedSubgroup j) {s : C.points} (hs : ¬ CentralSection s)
    (hc : SubgroupFunctor.range j ≤ C.G.pointCentralizer s) :
    B.derivedDimension < C.derivedDimension := by
  let f := B.derived.map C.derived j
  have hf : f ≫ C.d = B.d ≫ j := B.derived.map_comp C.derived j
  have hclosed : IsClosedSubgroup f := by
    apply C.derived.1.of_comp
    rw [hf]
    exact B.derived.1.comp hj
  obtain ⟨hB, -, aB⟩ := CoverPreimage.derivedSubgroup_smooth_connected_affine B.reductive B.derived
  obtain ⟨hC, cC, aC⟩ := CoverPreimage.derivedSubgroup_smooth_connected_affine C.reductive C.derived
  apply Lie.dimension_lt_of_proper_closedSubgroup f hclosed
  intro hi
  apply hs
  apply centralSection_of_derivedSubgroup_le C.reductive
  calc
    derivedSubgroup C.G = SubgroupFunctor.range C.d := C.derived.2.symm
    _ = SubgroupFunctor.range (f ≫ C.d) := (SubgroupFunctor.range_iso_comp (asIso f) C.d).symm
    _ = SubgroupFunctor.range (B.d ≫ j) := by rw [hf]
    _ ≤ SubgroupFunctor.range j := SubgroupFunctor.range_comp_le B.d j
    _ ≤ C.G.pointCentralizer s := hc

/-- Noncentrality in the quotient forces strict decrease for every pair of components. -/
theorem descendantDimension : DescendantDimensionStatement.{u} := by
  intro hcomp F _ _ G Q H q i s l E hn a b
  obtain ⟨fH, -, -⟩ := H.isClass
  obtain ⟨fG, -, -⟩ := G.isClass
  rw [Component.derivedDimension_eq_of_localGroupIso (fH.ψ a l),
    Component.derivedDimension_eq_of_localGroupIso (fG.ψ b i)]
  have hj : IsClosedSubgroup E.inclusion :=
    IsClosedSubgroup.iso_comp E.iso (descendantι_closed _ _ _)
  exact derivedDimension_lt_of_centralizing E.inclusion hj
    (fun hs => hn ((q.toCentralExtension.componentQuotient i).central_map hs))
    (E.inclusion_range_le hcomp)

end Langlands.Stabilization.Geometric.Descent
