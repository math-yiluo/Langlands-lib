import Langlands.GroupScheme.Loop.MapGroupImmersion
import Langlands.GroupScheme.TorsorOrbitQuotient

/-! # Change of group for homogeneous spaces over a formal disc -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.HomogeneousQuotientFromEmbedding

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {H G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  [IsAffineHom G.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]

set_option backward.isDefEq.respectTransparency false in
private theorem discOrbitProjection {i : H ⟶ G} [Mono i.hom.hom]
    (Q : HomogeneousQuotient i) [Q.scheme.left.IsQuasiAffine]
    (A : CommAlgCat.{u} k) (x : Framed G A) :
    ∃ (Z : Over (discSpec A).left) (q : x.P.X ⟶ Z), Z.left.IsQuasiAffine ∧
      (IsAffine Q.scheme.left → IsAffine Z.left) ∧
      OrbitProjection ((baseChange (discSpec A).hom).map i) x.P q := by
  let b := (discSpec A).hom
  have : IsAffine (discSpec A).left := inferInstanceAs (IsAffine (Spec _))
  have : IsAffineHom b := isAffineHom_of_isAffine b
  have : IsAffineHom (pullback.fst Q.scheme.hom b) :=
    MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom b)
  have : (Q.baseChange b).scheme.left.IsQuasiAffine :=
    Scheme.IsQuasiAffine.of_isAffineHom (pullback.fst Q.scheme.hom b)
  have : IsAffineHom (discGroup G A).X.hom :=
    MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom G.X.hom)
  have : Mono ((baseChange b).map i).hom.hom :=
    inferInstanceAs (Mono ((Over.pullback b).map i.hom.hom))
  obtain ⟨Z, q, hZ, hAff, hflat, hlfp, hsurj, hfib⟩ :=
    exists_orbit_quotient (Q.baseChange b) x.P
  refine ⟨Z, q, hZ, fun hQ => hAff ?_, hflat, hlfp, hsurj, hfib⟩
  exact isAffine_of_isAffineHom (pullback.fst Q.scheme.hom b)

variable [IsAffineHom H.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (ht : TwistedTorsorStatement.{u}) {i : H ⟶ G} [Mono i.hom.hom]

/-- An affine homogeneous space gives a closed immersion on affine tests. -/
theorem mapGroupOfTwists_isClosedImmersionOnAffines_of_affine
    (Q : HomogeneousQuotient i) [IsAffine Q.scheme.left] :
    IsClosedImmersionOnAffines (mapGroupOfTwists ht i) := by
  apply mapGroupOfTwists_isClosedImmersionOnAffines ht i
  intro A x
  obtain ⟨Z, q, _, hAff, hq⟩ := discOrbitProjection Q A x
  exact ⟨Z, q, hAff inferInstance, hq⟩

/-- A quasi-affine homogeneous space gives an immersion on affine tests. -/
theorem mapGroupOfTwists_isImmersionOnAffines_of_quasiAffine
    (Q : HomogeneousQuotient i) [Q.scheme.left.IsQuasiAffine] :
    IsImmersionOnAffines (mapGroupOfTwists ht i) := by
  apply mapGroupOfTwists_isImmersionOnAffines ht i
  intro A x
  obtain ⟨Z, q, hZ, _, hq⟩ := discOrbitProjection Q A x
  exact ⟨Z, q, hZ, hq⟩

end Langlands.GroupScheme.Loop
