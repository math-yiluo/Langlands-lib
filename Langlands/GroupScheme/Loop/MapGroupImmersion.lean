import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersion
import Langlands.GroupScheme.Loop.OrbitImmersion

/-! # Immersions on affine tests from orbit projections on the disc -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme.FppfTorsor

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {H G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
  [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (ht : TwistedTorsorStatement.{u}) (i : H ⟶ G) [Mono i.hom.hom]

/-- Affine orbit spaces of framed torsors give a closed immersion on affine tests. -/
theorem mapGroupOfTwists_isClosedImmersionOnAffines
    (h : ∀ (A : CommAlgCat.{u} k) (x : Framed G A),
      ∃ (Z : Over (discSpec A).left) (q : x.P.X ⟶ Z), IsAffine Z.left ∧
        OrbitProjection ((baseChange (discSpec A).hom).map i) x.P q) :
    IsClosedImmersionOnAffines (mapGroupOfTwists ht i) := by
  constructor
  · intro A
    apply extendClass_injective ht i (A := A)
    intro x
    obtain ⟨Z, q, hZ, hq⟩ := h A x
    exact ⟨Z, q, inferInstance, hq⟩
  · intro A y
    refine Quotient.inductionOn (show Grassmannian G A from y) ?_
    intro x
    obtain ⟨Z, q, hZ, hq⟩ := h A x
    obtain ⟨I, hI⟩ := DiscExtension.affine (x.frame.left ≫ q.left)
    exact ⟨I, fun B f => (mem_range_extendClass_map_iff ht i f x hq).trans (hI B f)⟩

/-- Quasi-affine orbit spaces of framed torsors give an immersion on affine tests. -/
theorem mapGroupOfTwists_isImmersionOnAffines
    (h : ∀ (A : CommAlgCat.{u} k) (x : Framed G A),
      ∃ (Z : Over (discSpec A).left) (q : x.P.X ⟶ Z), Z.left.IsQuasiAffine ∧
        OrbitProjection ((baseChange (discSpec A).hom).map i) x.P q) :
    IsImmersionOnAffines (mapGroupOfTwists ht i) := by
  constructor
  · intro A
    apply extendClass_injective ht i (A := A)
    intro x
    obtain ⟨Z, q, hZ, hq⟩ := h A x
    exact ⟨Z, q, inferInstance, hq⟩
  · intro A y
    refine Quotient.inductionOn (show Grassmannian G A from y) ?_
    intro x
    obtain ⟨Z, q, hZ, hq⟩ := h A x
    obtain ⟨I, s, hI⟩ := DiscExtension.quasiAffine (x.frame.left ≫ q.left)
    exact ⟨I, s, fun B f => (mem_range_extendClass_map_iff ht i f x hq).trans (hI B f)⟩

end Langlands.GroupScheme.Loop
