import Langlands.GroupScheme.Loop.DiscTensor
import Langlands.GroupScheme.AffineWeilRestrictionMaps
import Langlands.GroupScheme.AffineWeilSmooth
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.ResidueGaloisCocycle

/-! # Finite jet groups of smooth affine groups on the disc -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Langlands.GroupScheme.Loop.Jets

open DiscTensor Langlands.GroupScheme.Lie

variable {K : Type u} [Field K] (n : ℕ)
  (G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
  [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom H.X.hom] [Smooth H.X.hom]

local notation "κ" => CommRingCat.of K
local notation "R₀" => PowerSeries K
local notation "B₀" => RingAt K n

abbrev reductionGroup := (baseChange (algebraBaseMap R₀ B₀)).obj G

instance reductionAffine : IsAffine (reductionGroup n G).X.left := by
  have : IsAffineHom (reductionGroup n G).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd G.X.hom (algebraBaseMap R₀ B₀)))
  exact isAffine_of_isAffineHom (reductionGroup n G).X.hom

instance reductionSmooth : Smooth (reductionGroup n G).X.hom :=
  inferInstanceAs (Smooth (pullback.snd G.X.hom (algebraBaseMap R₀ B₀)))

/-- Restrict the group on the truncated disc along the finite free algebra. -/
def group : GroupScheme (Spec κ) := AffineWeil.groupScheme K B₀ (reductionGroup n G)

instance affine : IsAffineHom (group n G).X.hom := by
  unfold group
  infer_instance

instance smooth : Smooth (group n G).X.hom :=
  AffineWeil.smooth_groupScheme K B₀ (reductionGroup n G)

instance comm [IsCommMonObj G.X] : IsCommMonObj (group n G).X := by
  unfold group reductionGroup
  infer_instance

variable {G H} in
/-- Functoriality of the finite jet group in the model. -/
def hom (f : G ⟶ H) : group n G ⟶ group n H :=
  AffineWeil.map K B₀ ((baseChange (algebraBaseMap R₀ B₀)).map f)

variable (A : CommAlgCat.{u} K)

/-- Points of the jet group on a coefficient algebra. -/
def points : (group n G).affinePoints A ≃* AffinePoints G (B₀ ⊗[K] A) :=
  (AffineWeil.pointsEquiv K B₀ (reductionGroup n G) A).trans
    (affineBaseChangeEquiv R₀ B₀ G (B₀ ⊗[K] A))

variable {A} {A' : CommAlgCat.{u} K} in
theorem points_natural (a : A ⟶ A') (x : (group n G).affinePoints A) :
    points n G A' ((group n G).affinePointMap a x) =
      affineMap G ((Algebra.TensorProduct.lTensor (S := B₀) B₀ a.hom).restrictScalars R₀)
        (points n G A x) := by
  unfold points
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  refine (congrArg (affineBaseChangeEquiv R₀ B₀ G (B₀ ⊗[K] A'))
    (AffineWeil.pointsEquiv_naturality K B₀ (reductionGroup n G) a.hom x)).trans ?_
  have h := affineBaseChangeEquiv_naturality R₀ B₀ G (A := B₀ ⊗[K] A) (B := B₀ ⊗[K] A')
    (Algebra.TensorProduct.lTensor (S := B₀) B₀ a.hom)
    (AffineWeil.pointsEquiv K B₀ (reductionGroup n G) A x)
  exact h

variable {G H} in
theorem points_target (f : G ⟶ H) (x : (group n G).affinePoints A) :
    points n H A ((group n G).affinePointsTarget (hom n f) A x) =
      points n G A x ≫ f.hom.hom := by
  unfold points
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  have h₁ := AffineWeil.map_affinePoints K B₀ (G := reductionGroup n G) (H := reductionGroup n H)
    ((baseChange (algebraBaseMap R₀ B₀)).map f) A x
  have h₂ := affineBaseChangeEquiv_target R₀ B₀ f (A := B₀ ⊗[K] A)
    (AffineWeil.pointsEquiv K B₀ (reductionGroup n G) A x)
  exact (congrArg (affineBaseChangeEquiv R₀ B₀ H (B₀ ⊗[K] A)) h₁).trans h₂

/-- Truncation on points of the positive loop group. -/
def projectPoint : (positive (k := κ) G).obj A →* (group n G).affinePoints A :=
  (points n G A).symm.toMonoidHom.comp (affineMap G (truncate A n K))

theorem points_projectPoint (x : (positive (k := κ) G).obj A) :
    points n G A (projectPoint n G A x) = affineMap G (truncate A n K) x :=
  (points n G A).apply_symm_apply _

variable {A} {A' : CommAlgCat.{u} K} in
theorem projectPoint_natural (a : A ⟶ A') (x : (positive (k := κ) G).obj A) :
    projectPoint n G A' ((positive (k := κ) G).map a x) =
      (group n G).affinePointMap a (projectPoint n G A x) := by
  apply (points n G A').injective
  rw [points_natural, points_projectPoint, points_projectPoint]
  let t := (Algebra.TensorProduct.lTensor (S := B₀) B₀ a.hom).restrictScalars R₀
  have ht : t.comp (truncate A n K) = (truncate A' n K).comp (discMap (k := κ) a) :=
    AlgHom.ext (truncate_natural A n K a.hom)
  have h₁ := affineMap_comp G (A := PowerSeries A) (B := PowerSeries A') (C := B₀ ⊗[K] A')
    (discMap (k := κ) a) (truncate A' n K) x
  have h₂ := affineMap_comp G (A := PowerSeries A) (B := B₀ ⊗[K] A) (C := B₀ ⊗[K] A')
    (truncate A n K) t x
  have h₃ := congrArg (fun g : PowerSeries A →ₐ[R₀] B₀ ⊗[K] A' =>
    affineMap G (A := PowerSeries A) (B := B₀ ⊗[K] A') g x) ht
  exact h₁.symm.trans (h₃.symm.trans h₂)

variable {G H} in
theorem projectPoint_target (f : G ⟶ H) (x : (positive (k := κ) G).obj A) :
    projectPoint n H A (G.affinePointsTarget f ((disc κ).obj A) x) =
      (group n G).affinePointsTarget (hom n f) A (projectPoint n G A x) := by
  apply (points n H A).injective
  rw [points_target, points_projectPoint, points_projectPoint]
  rfl

/-- Every finite jet of positive length lifts over the same coefficient ring. -/
theorem projectPoint_surjective (hn : 0 < n) : Function.Surjective (projectPoint n G A) := by
  have : IsAdicComplete (RingHom.ker (truncate A n K)) (PowerSeries A) := by
    rw [truncate_ker]
    exact complete A n hn
  have h := ResidueCocycle.affinePointMap_surjective_of_isAdicComplete
    (R := R₀) (B := PowerSeries A) («κ» := B₀ ⊗[K] A) G (truncate A n K) (truncate_surjective A n K)
  intro y
  obtain ⟨x, hx⟩ := h (points n G A y)
  refine ⟨x, (points n G A).injective ?_⟩
  rw [points_projectPoint]
  exact hx

/-- The kernel of projection is trivial on the truncated disc. -/
theorem congruent (x : (positive (k := κ) G).obj A) (hx : projectPoint n G A x = 1) :
    affineMap G (Ideal.Quotient.mkₐ (PowerSeries K) (ideal A n)) x = 1 := by
  have h : affineMap G (A := PowerSeries A) (B := B₀ ⊗[K] A) (truncate A n K) x = 1 := by
    rw [← points_projectPoint, hx, map_one]
  have he : (equiv A n K).toAlgHom.comp (truncate A n K) =
      Ideal.Quotient.mkₐ (PowerSeries K) (ideal A n) :=
    AlgHom.ext fun z => (equiv A n K).apply_symm_apply (proj A n z)
  have h₁ := affineMap_comp G (A := PowerSeries A) (B := B₀ ⊗[K] A) (C := RingAt A n)
    (truncate A n K) (equiv A n K).toAlgHom x
  rw [h, map_one] at h₁
  rw [← he]
  exact h₁

/-- The natural projection to the finite jet group. -/
def projection : positive (k := κ) G ⟶ (group n G).affinePointFunctor where
  app A := GrpCat.ofHom (projectPoint n G A)
  naturality _ _ a := by
    ext x
    exact projectPoint_natural n G a x

end Langlands.GroupScheme.Loop.Jets
