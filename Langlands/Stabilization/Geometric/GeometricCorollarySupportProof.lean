import Langlands.Stabilization.Geometric.GeometricCorollarySupport
import Langlands.Stabilization.Geometric.Descent.OrbitAdmissibility
import Langlands.Stabilization.Geometric.GeometricCorollaryProof
import Langlands.Stabilization.Geometric.ProductAdmissibilityProof

/-! # The passage from Global Theorem 1 to 1′ with the support of products -/

noncomputable section

open Langlands.Global Filter

universe u v w r s

namespace Langlands.Stabilization.Geometric

namespace DistributionBasis

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V}

/-- Every semisimple class of a basis is an orbit, on which the Weyl tuple is constant. -/
theorem weylFinite (D : DistributionBasis ζ V T) : D.WeylFinite := by
  intro e
  obtain ⟨j, x, hc, -, -⟩ := (D.semisimple e).property
  rw [hc, GlobalCentralTorus.weylTuple_image_orbit]
  exact Set.finite_singleton _

end DistributionBasis

/-- `GeometricCorollaryStatement` and `ProductAdmissibilityStatement` give
`GeometricCorollarySupportStatement`. -/
theorem geometricCorollarySupport_of
    (hGC : GeometricCorollaryStatement.{u,v,w,r,s})
    (hPA : ProductAdmissibilityStatement.{u,v,w,r}) :
    GeometricCorollarySupportStatement.{u,v,w,r,s} := by
  intro hEL F _ _ _ C b L O hin hsol hind i Vram Vfund hV H
  have hP := hPA (L i) (O i).X (O i).restriction (DistributionBasis.weylFinite _)
    (fun j => DistributionBasis.weylFinite _) H.support
  exact hGC hEL C b L O hin hsol hind i Vram Vfund hV
    { sM := H.sM, quasi := H.quasi, variation := H.variation, discrete := H.discrete,
      level := H.level, global := H.global, largeΓ := hP.1, largeΔ := hP.2 }

/-- Corollary 10.4 of STF I with the support of products in place of their admissibility. -/
theorem geometricCorollarySupport : GeometricCorollarySupportStatement.{u,v,w,r,s} :=
  geometricCorollarySupport_of geometricCorollary productAdmissibility

end Langlands.Stabilization.Geometric
