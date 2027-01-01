import Langlands.Endoscopy.MW.KCentre
import Langlands.Endoscopy.MW.KPinnedProof
import Langlands.Endoscopy.MW.CentralTransportProof

/-! # Coherence of centre transport in a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

attribute [local instance] componentAffine componentFiniteType geometricAffine

namespace KSpace

local instance changedFinite (C : Component ℝ) :
    LocallyOfFiniteType ((baseChange (algebraBaseMap ℝ (AlgebraicClosure ℝ))).obj C.G).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd C.G.X.hom
    (algebraBaseMap ℝ (AlgebraicClosure ℝ))))

/-- The comparison on geometric points is the given frame map at the identity test. -/
theorem comparison_point {G H : GroupScheme (Spec (CommRingCat.of ℝ))}
    (E : LocalGroupIso G H (barSpec ℝ)) (x : rationalPoints (geometricGroup G)) :
    baseChangeBasePointsEquiv (barSpec ℝ).hom H (rationalPoints.mapEquiv E.toBaseChangeIso x) =
    E.toFun (𝟙 _) (baseChangeBasePointsEquiv (barSpec ℝ).hom G x) := by
  let T := Over.mk (𝟙 (barSpec ℝ).left)
  let t : barSpec ℝ ⟶ (Over.map (barSpec ℝ).hom).obj T :=
    Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ 𝟙 _ ≫ (barSpec ℝ).hom = (barSpec ℝ).hom
      simp only [Category.id_comp])
  have ht : t ≫ LocalGroupIso.baseChangeTestPoint T = 𝟙 (barSpec ℝ) := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  change t ≫ baseChangePointsEquiv (barSpec ℝ).hom H T (x ≫ E.toBaseChangeIso.hom.hom.hom) =
    E.toFun (𝟙 _) (t ≫ baseChangePointsEquiv (barSpec ℝ).hom G T x)
  erw [E.toBaseChangeIso_hom_points T x, ← E.naturality, ht]

variable (K : KSpace) (i j l : K.family.Index)

theorem shiftPoint_comp :
    K.shiftPoint i l = rationalPoints.mapEquiv (K.comparison i j) (K.shiftPoint j l) *
      K.shiftPoint i j := by
  let P (m : K.family.Index) :=
    baseChangeBasePointsEquiv (barSpec ℝ).hom (K.family.component m).G
  have shift (m n : K.family.Index) : P m (K.shiftPoint m n) = K.maps.shift m n :=
    (P m).apply_symm_apply _
  have step : P i (rationalPoints.mapEquiv (K.comparison i j) (K.shiftPoint j l)) =
      (K.frame.ψ i j).toFun (𝟙 _) (P j (K.shiftPoint j l)) :=
    comparison_point (K.frame.ψ i j) (K.shiftPoint j l)
  apply (P i).injective
  refine Eq.trans ?_ (map_mul (P i)
    (rationalPoints.mapEquiv (K.comparison i j) (K.shiftPoint j l)) (K.shiftPoint i j)).symm
  have h := step.trans (congrArg ((K.frame.ψ i j).toFun (𝟙 _)) (shift j l))
  exact ((shift i l).trans (K.maps.compose i j l)).trans
    (congrArg₂ (· * ·) h (shift i j)).symm

variable (p : ComponentPin (K.family.component i)) (q : ComponentPin (K.family.component j))
  (r : ComponentPin (K.family.component l))

theorem centre_exists : ∃! c : K.Centre j q ≃ K.Centre i p, K.CarriesCentre i j p q c :=
  ((centralTransport q.toSplitPinning p.toSplitPinning (K.comparison i j)).2.2
    (geometricTwist (K.θ j)) (geometricTwist (K.θ i)) (K.shiftPoint i j)
    (K.comparison_twist i j)).1

theorem centre_comp {c : K.Centre j q → K.Centre i p} {d : K.Centre l r → K.Centre j q}
    (hc : K.CarriesCentre i j p q c) (hd : K.CarriesCentre j l q r d) :
    K.CarriesCentre i l p r (c ∘ d) := by
  unfold CarriesCentre at *
  rw [K.comparison_comp i j l, K.shiftPoint_comp i j l]
  exact hd.comp hc (K.comparison_twist i j)

theorem centre_id : K.CarriesCentre i i p p id := by
  obtain ⟨e, he, _⟩ := K.centre_exists i i p p
  have h := K.centre_comp i i i p p p he he
  have eq : (e : K.Centre i p → K.Centre i p) = id := by
    funext x
    exact e.injective (congrFun (CentralFibre.Carries.unique h he) x)
  rw [← eq]
  exact he

end KSpace

theorem kCentre : KCentreStatement := by
  intro K i j p q
  exact ⟨K.centre_exists i j p q, K.centre_id i p, fun l r =>
    ⟨K.shiftPoint_comp i j l, fun _ _ => K.centre_comp i j l p q r⟩⟩

end Langlands.Endoscopy.MW
