import Langlands.GroupScheme.Loop.NormalizedLoops

/-! # Evaluation on the punctured disc and normalization -/

noncomputable section
universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Loop

open CommutativeAlgebra.NormalizedCover IntegralModel
open Langlands.AlgebraicGeometry.PointTopology

variable {K : Type u} [Field K]
local notation "A" => CommAlgCat.of (CommRingCat.of K) K
local notation "O" => CommAlgCat.of (CommRingCat.of (PowerSeries K)) (PowerSeries K)
local notation "F" => CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)

private theorem restricted_self (R L : Type u) [CommRing R] [Field L] [Algebra R L] :
    (AffineWeil.restrictScalars R L).obj (CommAlgCat.of (CommRingCat.of L) L) =
      CommAlgCat.of (CommRingCat.of R) L := by
  have h : Algebra.compHom L (algebraMap R L) = (inferInstance : Algebra R L) := by
    apply Algebra.algebra_ext
    intro x
    rfl
  exact congrArg (fun a : Algebra R L => letI := a; CommAlgCat.of (CommRingCat.of R) L) h

private theorem coeff_left (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    (x : puncturedSpec A ⟶ G.X) : (loopCoefficients G x).left = x.left := by
  change 𝟙 _ ≫ x.left = x.left
  exact Category.id_comp _

private theorem coeff_map {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    (f : G ⟶ H) (x : (loop G).obj A) :
    loopCoefficients H (targetLoop f x) = loopCoefficients G x ≫ f.hom.hom := by
  apply Over.OverMorphism.ext
  erw [coeff_left H, Over.comp_left, coeff_left G]

private theorem coeff_section (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    (x : rationalPoints G) :
    let r := CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
      (Algebra.ofId (PowerSeries K) (LaurentSeries K))
    loopCoefficients G (sectionLoop G x) =
      G.affinePointMap r (rationalPointEquiv (PowerSeries K) G.X x) := by
  intro r
  apply Over.OverMorphism.ext
  refine (coeff_left G (sectionLoop G x)).trans ?_
  let b := Spec.algebraMap (PowerSeries K) (LaurentSeries K)
  change b ≫ 𝟙 _ ≫ x.left = b ≫ (rationalPointEquiv (PowerSeries K) G.X x).left
  exact congrArg (b ≫ ·)
    ((Category.id_comp x.left).trans (rationalPointEquiv_left (PowerSeries K) G.X x).symm)

private theorem sections {C X : Type u} [CommRing C] [Algebra (PowerSeries K) C]
    [AddCommGroup X] {W : Type v} [Group W]
    {ρ : W →* (C →ₐ[PowerSeries K] C)} {τ : W →* (X ≃ₗ[ℤ] X)}
    {G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    (j : G.affinePointFunctor ⟶ FixedWeil.pointFunctor ρ τ) (x : rationalPoints G) :
    let r := CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
      (Algebra.ofId (PowerSeries K) (LaurentSeries K))
    weilLoop j (sectionLoop G x) =
      FixedWeil.map ρ τ r (j.app O (rationalPointEquiv (PowerSeries K) G.X x)) := by
  intro r
  exact (congrArg (j.app F) (coeff_section G x)).trans
    (ConcreteCategory.congr_hom (j.naturality r) (rationalPointEquiv (PowerSeries K) G.X x))

private theorem generic_app {R L : Type u} [CommRing R] [Field L] [Algebra R L]
    {P Q : CommAlgCat.{u} (CommRingCat.of R) ⥤ GrpCat.{u}} (j : P ⟶ Q)
    (h : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars R L) j)) :
    IsIso (j.app (CommAlgCat.of (CommRingCat.of R) L)) := by
  rw [← restricted_self R L]
  exact NatIso.isIso_app_of_isIso (Functor.whiskerLeft (AffineWeil.restrictScalars R L) j)
    (CommAlgCat.of (CommRingCat.of L) L)

private theorem square {C X : Type u} [CommRing C] [Algebra (PowerSeries K) C]
    [Module.Finite (PowerSeries K) C] [AddCommGroup X] {W : Type v} [Group W]
    (ρ : W →* (C →ₐ[PowerSeries K] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine G.X.left] [IsAffine H.X.left]
    (j : G.affinePointFunctor ⟶ FixedWeil.pointFunctor ρ τ)
    (d : H.affinePointFunctor ≅ FixedWeil.pointFunctor (action (LaurentSeries K) ρ) τ)
    (x : (loop G).obj A) :
    let f := AffinePointComparison.map (normalizedComparison (LaurentSeries K) ρ τ j d)
    let pull := FixedWeil.coverMapHom ρ (action (LaurentSeries K) ρ) τ
      (pullback (PowerSeries K) (LaurentSeries K) C) (action_pullback (LaurentSeries K) ρ) F
    weilLoop d.hom (targetLoop f x) = pull (weilLoop j x) := by
  intro f pull
  have he := AffinePointComparison.map_points (normalizedComparison (LaurentSeries K) ρ τ j d)
    F (loopCoefficients G x)
  have h : loopCoefficients H (targetLoop f x) = d.inv.app F (pull (weilLoop j x)) :=
    (coeff_map f x).trans he
  exact (congrArg (d.hom.app F) h).trans
    (ConcreteCategory.congr_hom (d.inv_hom_id_app F) (pull (weilLoop j x)))

set_option maxHeartbeats 1000000 in
theorem normalizedLoops : NormalizedLoopsStatement.{u,v} := by
  intro K C X _ _ _ _ _ W _ ρ τ G _ j hj o l r
  have hjl : IsIso (j.app l) := generic_app j hj
  refine ⟨(asIso (j.app l)).groupIsoToMulEquiv.bijective.comp (loopCoefficients G).bijective,
    sections j, ?_⟩
  intro H _ d f σ pull x y
  have hi : Function.Injective (weilLoop d.hom) :=
    (d.app l).groupIsoToMulEquiv.injective.comp (loopCoefficients H).injective
  rw [← hi.eq_iff, square ρ τ G H j d x, sections d.hom y]
  exact eq_comm

end Langlands.GroupScheme.Loop

