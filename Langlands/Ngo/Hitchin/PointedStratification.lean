import Langlands.Ngo.Hitchin.CameralNormalization
import Langlands.Ngo.Hitchin.PointedTorsor

/-!
# Strata for the pointed normalization space

Ngô §5.3, formula (5.3.3). Pull back the space of simultaneous
normalizations along the map that forgets the choice of lift.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Hitchin

/-- The space of normalizations with a marked lift, over the pointed base. -/
def pointedNormalization {B : Scheme.{u}} (X : Over B) [Smooth X.hom]
    {A : Over B} {T C : Over X.left} (rs : C.left.Opens) (a : Parameter X C A)
    (π : T ⟶ C) (x : A ⟶ X) {N : Scheme.{u}} (p : N ⟶ (regularBase X rs a).left) :
    Over (pointedBase X rs a π x).left :=
  Over.mk (pullback.snd p (forgetToRegular X rs a π x))

/-- A finite frontier stratification by integral locally closed pieces with
finite surjective radicial restriction, including connected component control
upstairs and a greatest stratum when the base is irreducible. -/
def HasNormalizationStrata {N P : Scheme.{u}} (f : N ⟶ P) : Prop :=
  ∃ S : RadicialStratification f,
    (∀ i, IsHomeomorph (pullback.snd f (S.inclusion i)).base ∧
      IrreducibleSpace (pullback f (S.inclusion i) : Scheme.{u}) ∧
      ∃ n : N, Set.range (pullback.fst f (S.inclusion i)) ⊆ connectedComponent n) ∧
    (IrreducibleSpace P → ∃! i, IsTop i ∧ IsOpen {z | S.strata.label z = i} ∧
      Dense {z | S.strata.label z = i})

/-- For any universal family of cameral normalizations on the generically
regular open, the projection of its pointed base change has the stratification
of §5.3.3. This includes the stratification after a geometric field extension. -/
def PointedStratificationStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
      (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
      (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
      (W : GroupScheme X.left) [IsFinite W.X.hom] [Etale W.X.hom]
      (ρ : SchemeAction W T) (hπ : ρ.IsInvariant π) (a : Parameter X C A) (x : A ⟶ X),
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      ∀ (N : Scheme.{u}) (p : N ⟶ (regularBase X rs a).left)
        (M : CameralNormalization X (regularParameter X rs a) ρ π hπ p), M.IsUniversal →
        let f := (pointedNormalization X rs a π x p).hom
        IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f ∧
        BijectiveOnGeometricPoints f ∧ HasNormalizationStrata f ∧
        ∀ (Y : Scheme.{u}) [AlgebraicGeometry.IsNoetherian Y]
          (g : Y ⟶ (pointedBase X rs a π x).left),
          BijectiveOnGeometricPoints (pullback.snd f g) ∧
          HasNormalizationStrata (pullback.snd f g)

end Langlands.Ngo.Hitchin
