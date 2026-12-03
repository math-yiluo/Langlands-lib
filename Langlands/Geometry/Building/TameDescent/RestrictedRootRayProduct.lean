import Langlands.Geometry.Building.MaximalUnramifiedBuildingData
import Langlands.Geometry.Building.RootDatumValuation
import Langlands.GroupScheme.Rational.DynamicRootProductsLargerSupport
import Langlands.GroupScheme.Rational.OrderedProductAlgebra
import Langlands.GroupScheme.Rational.OrderedProductMaps
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Torus.WeightRestriction

/-! # Uniqueness of ordered coordinates on restriction rays -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.GroupScheme.RelativeRoot.CentralExtension

namespace Langlands.Geometry.Building.MaximalUnramified

/-- The ordered product of the actual upper root groups for the lower
restriction rays is injective on rational points. -/
def RestrictedRootRayProductInjectiveStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (BG : BuildingData F G) (BH : BuildingData F H) (q : BG.S ⟶ BH.S),
    (∀ b ∈ relativeRoots BH.i, q ≫ b ∈ relativeRoots BG.i) →
    ∀ (ν : cocharacterLattice BG.S) (n : ℕ) (α : Fin n → characterLattice BG.S),
      Function.Injective α →
      Set.range α = indivisiblePositiveRoots BG.i ν →
      Function.Injective (orderedProduct
        (fun j => (rootGroupPoints (CommGroupScheme.groupHom q ≫ BH.i) (α j)).subtype))

set_option maxHeartbeats 2700000 in
theorem orderedRestrictedRootRayProduct_injective : RestrictedRootRayProductInjectiveStatement.{u} := by
  intro F _ _ _ _ G H _ _ BG BH q hroots ν n α hinj hα
  let : Smooth H.X.hom := BH.isConnectedReductive.smooth
  let Q := CommGroupScheme.groupHom q ≫ BH.i
  have hS := BG.isMaximalSplitTorus.isSplitSubtorus.1
  have hT := BH.isMaximalSplitTorus.isSplitSubtorus.1
  have hsub : relativeRoots Q ⊆ relativeRoots BG.i := by
    intro a ha
    obtain ⟨-, b, hb, hab⟩ := (mem_roots_comp_iff hT hS q BH.i a).mp ha
    exact hab ▸ hroots b hb
  have hR := relativeRootSystem (UnramifiedClosure F) G BG.isConnectedReductive BG.S BG.i
    BG.isMaximalSplitTorus
  have hdisj (b : characterLattice BG.S) (hb : b ∈ indivisiblePositiveRoots BG.i ν)
      (d : characterLattice BG.S) (hd : d ∈ indivisiblePositiveRoots BG.i ν) (hne : b ≠ d) :
      Disjoint (cyclicTail b 1 : Set (characterLattice BG.S)) (cyclicTail d 1 : Set _) :=
    disjoint_cyclicTail_indivisibleRoots BG.i hR hS hb.1 hd.1 hne
  let D := dynamicRootProductOfLargerSupport hS BG.i Q hsub ν n α hinj hα hdisj
  let : Mono D.unipotentInclusion.hom.hom := D.unipotentRep.1
  have hmono : Mono (orderedMultiplication D.factorInclusions) := by
    rw [← D.product_comp]
    infer_instance
  let X := Over.mk (𝟙 (Spec (CommRingCat.of (UnramifiedClosure F))))
  let J := fun r => rootGroupPoints Q (α r)
  let pts (v : ∀ r, J r) (r : Fin n) := ((D.factorRep r).pointsEquiv X).symm (v r)
  have heval (v : ∀ r, J r) :
      orderedPoints D.factorInclusions (pts v) = orderedProduct (fun r => (J r).subtype) v := by
    unfold orderedPoints orderedProduct
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext r
    exact (D.factorRep r).pointsEquiv_symm_comp (v r)
  intro v w h
  have hpts : pts v = pts w := (mono_orderedMultiplication_iff D.factorInclusions).mp hmono X
    (by rw [heval v, heval w]; exact h)
  funext r
  exact ((D.factorRep r).pointsEquiv X).symm.injective (congrFun hpts r)

end Langlands.Geometry.Building.MaximalUnramified
