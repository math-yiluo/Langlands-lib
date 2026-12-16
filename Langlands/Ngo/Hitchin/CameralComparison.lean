import Langlands.Ngo.Hitchin.CameralNormalization
import Langlands.Ngo.Hitchin.PointedTorsor
import Langlands.GroupScheme.GenericTorsorDescent

/-!
# The auxiliary moduli problem for cameral normalizations

Ngô §5.2, Lemma 5.2.2. Keep the same source, projection to the curve
family and relative Weyl action in the two descriptions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {T C : Over X.left} (π : T ⟶ C)
    (rs : C.left.Opens) {W : GroupScheme X.left} (ρ : SchemeAction W T)
    {S : Over B} {Z : Over (family X S).left}
    (σ : SchemeAction ((baseChange (family X S).hom).obj W) Z)
    (γ : (Over.map (family X S).hom).obj Z ⟶ T)

/-- The auxiliary object of §5.2, on an arbitrary test scheme. The toral
map over `X` together with the projection to `S` gives the map to `T × S`. -/
def IsAuxiliaryCameralCover : Prop :=
  IsProper (Z.hom ≫ projection X S) ∧ Smooth (Z.hom ≫ projection X S) ∧
  IsFinite Z.hom ∧ Flat Z.hom ∧
  (∃ U : (family X S).left.Opens, Surjective (U.ι ≫ projection X S) ∧ σ.IsTorsorOn U) ∧
  (∀ (R : Over (family X S).left) (w : R ⟶ ((baseChange (family X S).hom).obj W).X)
      (z : R ⟶ Z), (Over.map (family X S).hom).map (σ.act w z) ≫ γ =
        ρ.act (baseChangePointsEquiv (family X S).hom W R w)
          ((Over.map (family X S).hom).map z ≫ γ)) ∧
  ∀ s : S.left, Dense ((Z.hom ≫ projection X S).fiberι s ⁻¹'
    ((γ.left ≫ π.left) ⁻¹' (rs : Set C.left)))

/-- A candidate factorization of the toral map specifies both the
characteristic and a map to the resulting cameral cover. -/
abbrev CameralFactorization (S : Over B) (Z : Over (family X S).left) :=
  Σ a : Parameter X C S, Z ⟶ cameralCover X π a

/-- A factorization giving an equivariant simultaneous normalization over
a characteristic in the generically regular open. -/
def IsNormalizingFactorization [Smooth X.hom] (hπ : ρ.IsInvariant π)
    (p : CameralFactorization X π S Z) : Prop :=
  genericallyRegular X rs p.1 = ⊤ ∧
  p.2.left ≫ cameralLift X π p.1 = γ.left ∧
  IsSimultaneousNormalization ((cameralCover X π p.1).hom ≫ projection X S) p.2.left ∧
  ∀ (R : Over (family X S).left) (w : R ⟶ ((baseChange (family X S).hom).obj W).X)
    (z : R ⟶ Z), σ.act w z ≫ p.2 = (cameralAction X p.1 ρ π hπ).act w (z ≫ p.2)

/-- The map to the auxiliary problem is invertible on test objects.
The recovered characteristic and normalization map are compatible with
maps of test schemes and of the underlying covers preserving the toral map. -/
def CameralComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (T C : Over X.left) [IsSeparated C.hom] (π : T ⟶ C)
      [IsFinite π.left] [Flat π.left] [Surjective π.left]
      (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
      (W : GroupScheme X.left) [IsFinite W.X.hom] [Etale W.X.hom]
      (ρ : SchemeAction W T) (hπ : ρ.IsInvariant π), SimplyTransitiveOver X rs π ρ →
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      ∀ (S : Over (Spec (CommRingCat.of k))) (Z : Over (family X S).left)
        (σ : SchemeAction ((baseChange (family X S).hom).obj W) Z)
        (γ : (Over.map (family X S).hom).obj Z ⟶ T),
        (IsAuxiliaryCameralCover X π rs ρ σ γ →
          ∃! p, IsNormalizingFactorization X π rs ρ σ γ hπ p) ∧
        ∀ p, IsNormalizingFactorization X π rs ρ σ γ hπ p →
          IsAuxiliaryCameralCover X π rs ρ σ γ ∧
          ∀ (S' : Over (Spec (CommRingCat.of k))) (f : S' ⟶ S)
            (Z' : Over (family X S').left)
            (σ' : SchemeAction ((baseChange (family X S').hom).obj W) Z')
            (γ' : (Over.map (family X S').hom).obj Z' ⟶ T)
            (p' : CameralFactorization X π S' Z'),
            IsNormalizingFactorization X π rs ρ σ' γ' hπ p' →
            ∀ (v : Z'.left ⟶ Z.left), v ≫ γ.left = γ'.left →
            let b := (Over.pullback X.hom).map f
            v ≫ Z.hom = Z'.hom ≫ b.left →
            p'.1 = b ≫ p.1 ∧
            ∃! r : (cameralCover X π p'.1).left ⟶ (cameralCover X π p.1).left,
              r ≫ cameralLift X π p.1 = cameralLift X π p'.1 ∧
              IsPullback r (cameralCover X π p'.1).hom (cameralCover X π p.1).hom b.left ∧
              p'.2.left ≫ r = v ≫ p.2.left

end Langlands.Ngo.Hitchin
