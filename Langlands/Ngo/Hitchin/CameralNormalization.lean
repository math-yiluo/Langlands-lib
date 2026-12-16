import Langlands.Ngo.Hitchin.Cameral
import Langlands.GroupScheme.InvariantPullback
import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization

/-!
# The moduli of simultaneous cameral normalizations

Ngô, §5.2, Proposition 5.2.1. Restrict the actual parameter to the open
of generically regular semisimple characteristics before forming the cover.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme
open scoped AlgebraicGeometry

universe u

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
    (rs : C.left.Opens) (a : Parameter X C A)

/-- The open of generically regular parameters as a scheme over the ground base. -/
def regularBase [Smooth X.hom] : Over B :=
  Over.mk ((genericallyRegular X rs a).ι ≫ A.hom)

/-- The open immersion into the original parameter scheme. -/
def regularInclusion [Smooth X.hom] : regularBase X rs a ⟶ A :=
  Over.homMk (genericallyRegular X rs a).ι (by rfl)

/-- Restriction of the parameter to the generically regular open. -/
def regularParameter [Smooth X.hom] : Parameter X C (regularBase X rs a) :=
  (Over.pullback X.hom).map (regularInclusion X rs a) ≫ a

theorem genericallyRegular_regularParameter [Smooth X.hom] :
    genericallyRegular X rs (regularParameter X rs a) = ⊤ := by
  rw [regularParameter, genericallyRegular_pullback]
  change (genericallyRegular X rs a).ι ⁻¹ᵁ genericallyRegular X rs a = ⊤
  exact top_unique fun s _ => s.property

variable {W : GroupScheme X.left} (ρ : SchemeAction W T) (π : T ⟶ C)

/-- The Weyl group pulled back to the curve family acts on the cameral cover. -/
abbrev cameralAction (hπ : ρ.IsInvariant π) :
    SchemeAction ((baseChange (family X A).hom).obj W) (cameralCover X π a) :=
  ρ.invariantPullback π a hπ

/-- An equivariant normalization over a test scheme mapping to the parameter space. -/
abbrev CameralNormalization (hπ : ρ.IsInvariant π) {S : Scheme.{u}} (b : S ⟶ A.left) :=
  RelativeEquivariantNormalization (q := (cameralCover X π a).hom) (projection X A)
    (cameralAction X a ρ π hπ) b

/-- For the cameral family on the generically regular open, the normalization
problem is represented by a finite type scheme with the geometric points of
that open. Taking `a` to be `evaluation X e` gives the universal case. -/
def CameralNormalizationStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom],
    StacksIsProjective X.hom →
    ∀ (A : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
      (T C : Over X.left) (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
      (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
      (W : GroupScheme X.left) [IsFinite W.X.hom] [Etale W.X.hom]
      (ρ : SchemeAction W T) (hπ : ρ.IsInvariant π) (a : Parameter X C A),
      letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
      let U := regularBase X rs a
      let c := regularParameter X rs a
      IsGenericallyEtaleCurveCover (cameralCover X π c).hom (projection X U) ∧
      ∃ (N : Scheme.{u}) (p : N ⟶ U.left) (M : CameralNormalization X c ρ π hπ p),
        M.IsUniversal ∧ IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p ∧
        LocallyOfFiniteType (p ≫ U.hom) ∧ QuasiCompact (p ≫ U.hom) ∧
        BijectiveOnGeometricPoints p

end Langlands.Ngo.Hitchin
