import Langlands.Ngo.Hitchin.CameralPicardDefect

/-! # Disc maps from integral squares with the normalized fixed Weil group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme
open scoped TensorProduct

namespace Langlands.GroupScheme.FixedWeil

variable {R B C X : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C] [AddCommGroup X] {W : Type v} [Group W]
  (ρ : W →* (B →ₐ[R] B)) (σ : W →* (C →ₐ[R] C)) (τ : W →* (X ≃ₗ[ℤ] X))
  (f : B →ₐ[R] C) (hf : ∀ w b, σ w (f b) = f (ρ w b))

/-- The change of cover acts on the values of a character by the ring map of covers. -/
theorem coverMap_app_apply (A : CommAlgCat.{u} (CommRingCat.of R)) (χ : points ρ τ A)
    (x : Multiplicative X) :
    Units.val (((coverMap ρ σ τ f hf).app A χ : points σ τ A).1 x) =
      Algebra.TensorProduct.map f (AlgHom.id R A) (χ.1 x : B ⊗[R] A) :=
  rfl

end Langlands.GroupScheme.FixedWeil

namespace Langlands.GroupScheme.AffinePointComparison

variable {R : CommRingCat.{u}} {G H : GroupScheme (Spec R)} [IsAffine G.X.left]
  [IsAffine H.X.left]

/-- The morphism recovered from the action of a homomorphism on affine points is the
homomorphism itself. -/
theorem map_pointsMap (φ : G ⟶ H) :
    map (Functor.whiskerLeft (algSpec R).rightOp (pointsMap φ)) = φ := by
  apply hom_ext G
  intro A p
  exact map_points _ A p

end Langlands.GroupScheme.AffinePointComparison

namespace Langlands.Ngo.Hitchin

open Langlands.GroupScheme.IntegralModel

section Disc
variable {Ω : Type u} [Field Ω] {ι : Type v} {M : Type u} {N : Type z}
  [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}
  (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)

/-- Pullback of equivariant characters from the cameral cover of a disc to its
normalization: the map of fixed Weil groups used by `normalizedComparison`. -/
abbrev normalizedCoverMap [Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α)] :
    FixedWeil.pointFunctor (Local.cameralAction α) (Local.characterAction P) ⟶
      FixedWeil.pointFunctor (Local.normalizedAction α) (Local.characterAction P) :=
  FixedWeil.coverMap (Local.cameralAction α)
    (CommutativeAlgebra.NormalizedCover.action (LaurentSeries Ω) (Local.cameralAction α))
    (Local.characterAction P)
    (CommutativeAlgebra.NormalizedCover.pullback (PowerSeries Ω) (LaurentSeries Ω)
      (Local.cameralAlgebra α))
    (CommutativeAlgebra.NormalizedCover.action_pullback (LaurentSeries Ω)
      (Local.cameralAction α))

/-- On values, `normalizedCoverMap` is the normalization map tensored with the
test algebra. -/
theorem normalizedCoverMap_app_apply [Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α)]
    (A : CommAlgCat.{u} (CommRingCat.of (PowerSeries Ω)))
    (χ : FixedWeil.points (Local.cameralAction α) (Local.characterAction P) A)
    (m : Multiplicative M) :
    Units.val (((normalizedCoverMap α).app A χ :
        FixedWeil.points (Local.normalizedAction α) (Local.characterAction P) A).1 m) =
      Algebra.TensorProduct.map (Local.normalizationMap α) (AlgHom.id (PowerSeries Ω) A)
        (χ.1 m : Local.cameralAlgebra α ⊗[PowerSeries Ω] A) :=
  rfl

variable {G H : CommGroupScheme (Spec (.of (PowerSeries Ω)))}

/-- The integral square: on affine points, `f` followed by the identification `d`
equals `g` followed by pullback to the normalized cover. -/
def IsCameralDiscSquare [Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α)] (f : G ⟶ H)
    (g : affinePointFunctor G.toGrp ⟶
      FixedWeil.pointFunctor (Local.cameralAction α) (Local.characterAction P))
    (d : affinePointFunctor H.toGrp ≅
      FixedWeil.pointFunctor (Local.normalizedAction α) (Local.characterAction P)) : Prop :=
  Functor.whiskerLeft (algSpec (CommRingCat.of (PowerSeries Ω))).rightOp
      (pointsMap (CommGroupScheme.groupHom f)) ≫ d.hom =
    g ≫ normalizedCoverMap α

/-- An integral square identifies `f` with the morphism induced by the generic
normalized comparison. -/
theorem groupHom_eq_of_square [Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α)]
    [IsAffine G.toGrp.X.left] [IsAffine H.toGrp.X.left] (f : G ⟶ H)
    (g : affinePointFunctor G.toGrp ⟶
      FixedWeil.pointFunctor (Local.cameralAction α) (Local.characterAction P))
    (d : affinePointFunctor H.toGrp ≅
      FixedWeil.pointFunctor (Local.normalizedAction α) (Local.characterAction P))
    (hsq : IsCameralDiscSquare α f g d) :
    CommGroupScheme.groupHom f = AffinePointComparison.map
      (normalizedComparison (LaurentSeries Ω) (Local.cameralAction α) (Local.characterAction P)
        g d) := by
  have h : normalizedComparison (LaurentSeries Ω) (Local.cameralAction α)
      (Local.characterAction P) g d =
      Functor.whiskerLeft (algSpec (CommRingCat.of (PowerSeries Ω))).rightOp
        (pointsMap (CommGroupScheme.groupHom f)) := by
    unfold normalizedComparison
    rw [← Category.assoc]
    change (g ≫ normalizedCoverMap α) ≫ d.inv = _
    rw [← hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h, AffinePointComparison.map_pointsMap]

/-- `IsCameralDiscMap` from the affine and smooth side conditions, finiteness of the
cameral cover, the generic and tangent properties of `g`, and an integral square. -/
theorem isCameralDiscMap_of_square [Finite ι] (f : G ⟶ H) (hGa : IsAffine G.toGrp.X.left)
    (hHa : IsAffine H.toGrp.X.left) (hGs : Smooth G.toGrp.X.hom) (hHs : Smooth H.toGrp.X.hom)
    (hfin : Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α))
    (g : affinePointFunctor G.toGrp ⟶
      FixedWeil.pointFunctor (Local.cameralAction α) (Local.characterAction P))
    (d : affinePointFunctor H.toGrp ≅
      FixedWeil.pointFunctor (Local.normalizedAction α) (Local.characterAction P))
    (hg : IsIso (Functor.whiskerLeft
      (AffineWeil.restrictScalars (PowerSeries Ω) (LaurentSeries Ω)) g))
    (ht : FixedWeil.TangentComparison g) (hsq : IsCameralDiscSquare α f g d) :
    IsCameralDiscMap α f :=
  ⟨hGa, hHa, hGs, hHs, hfin, g, d, hg, ht, groupHom_eq_of_square α f g d hsq⟩

end Disc

end Langlands.Ngo.Hitchin
