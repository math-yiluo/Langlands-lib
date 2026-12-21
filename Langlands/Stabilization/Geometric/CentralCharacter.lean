import Langlands.Stabilization.Geometric.GlobalMaps
import Langlands.Global.AdelicLocalInclusion
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity
import Mathlib.Analysis.Complex.Basic

/-! # The common automorphic character and its restrictions -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G M : GlobalKGroup F}

namespace GlobalCentralTorus

variable (Z : GlobalCentralTorus G)

/-- Points of the chosen local torus. -/
abbrev LocalPoints (v : Place F) := rationalPoints (Z.localTorus v).Z.toGrp

/-- The central group `Z_V` for a finite set of places. -/
abbrev Points (V : Finset (Place F)) := ∀ v : V, Z.LocalPoints v.val

/-- The common torus embedded in a tuple of components. -/
def embedAt (V : Finset (Place F)) (j : G.Indices V) :
    Z.Points V →* G.ComponentPoints V j :=
  MonoidHom.pi fun v : V =>
    (rationalPoints.map ((Z.localTorus v.val).embed (j v))).comp
      (Pi.evalMonoidHom (fun w : V => Z.LocalPoints w.val) v)

/-- The common torus embedded in a single adelic component. -/
def embedAdeles (i : G.Index) :
    AdelicGroupPoints F Z.Z.toGrp →* AdelicGroupPoints F (G.component i).G :=
  affinePointsTarget Z.Z.toGrp (Z.embed i) (CommAlgCat.of F (Adeles F))

/-- Rational points of the common torus in each local model. -/
def rationalAt (V : Finset (Place F)) : rationalPoints Z.Z.toGrp →* Z.Points V :=
  MonoidHom.pi fun v : V => (rationalPoints.map (Z.identify v.val).hom).comp
    (GaloisPointComparison.rationalExtend F (AtPlace F v.val) Z.Z.toGrp)

/-- Undo the local identification, then pass to points with coefficients in the
completion used to define the adelic coordinate. -/
def toPlacePoints (v : Place F) : Z.LocalPoints v →* PlaceGroupPoints F Z.Z.toGrp v :=
  (affinePointMap Z.Z.toGrp (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)).comp
    ((GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) Z.Z.toGrp).toMonoidHom.comp
      (rationalPoints.map (Z.identify v).inv))

/-- An automorphic character of the central torus, recorded on the adelic group. -/
structure Character where
  character : AdelicGroupPoints F Z.Z.toGrp →ₜ* ℂˣ
  principal : ∀ z, character (AdelicGroupPoints.rational F Z.Z.toGrp z) = 1

namespace Character

variable {Z} (ζ : Z.Character)

/-- The unitary condition when required. -/
def IsUnitary : Prop := ∀ z, ‖(ζ.character z : ℂ)‖ = 1

/-- Restriction along the local inclusion, with the evaluation topology. -/
def atPlace (v : Place F) : PlaceGroupPoints F Z.Z.toGrp v →ₜ* ℂˣ :=
  letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  ζ.character.comp (AdelicGroupPoints.ofPlaceContinuous F Z.Z.toGrp v)

/-- Restriction written on the chosen local model of the torus. -/
def localCharacter (v : Place F) : Z.LocalPoints v →* ℂˣ :=
  (ζ.atPlace v).toMonoidHom.comp (Z.toPlacePoints v)

/-- The product of the local restrictions on `Z_V`. -/
def onPlaces (V : Finset (Place F)) : Z.Points V →* ℂˣ where
  toFun z := ∏ v : V, ζ.localCharacter v.val (z v)
  map_one' := by simp
  map_mul' z w := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

end Character

end GlobalCentralTorus

/-- The Levi and ambient characters agree under the common central identification. -/
def GlobalLeviEmbedding.Center.RespectsCharacter {m : GlobalLeviEmbedding M G}
    {Z : GlobalCentralTorus G} {W : GlobalCentralTorus M} (e : m.Center Z W)
    (ζ : Z.Character) (ω : W.Character) : Prop :=
  ∀ z, ω.character z =
    ζ.character (affinePointsTarget W.Z.toGrp e.iso.hom (CommAlgCat.of F (Adeles F)) z)

end Langlands.Stabilization.Geometric
