import Langlands.Stabilization.Geometric.UnramifiedTensorParts
import Langlands.Stabilization.Geometric.UnramifiedProductNormalization
import Langlands.Stabilization.Geometric.UnramifiedEllipticProjection

/-! Product bases from the orbital integrals on the two sets of places. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric.CoefficientSystem.Resolved

open PlaceProjection OrbitalLevis UnipotentSeries

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {S : Finset (Place F)} {A : CoefficientCase.{u,v,w,r} F}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

/-- Geometric and measure data at a single enlargement. The rational
projection condition is restricted to the complement of the unipotent part. -/
structure BasisData (X : C.Resolved) (Y : A.Enlargement S) where
  member : Y.atLevel ∈ X.cases
  tests : finiteHecke A.ζ (S \ A.V) ≤ Y.P.tests
  measured : ∀ k, MeasuredClass k ((Y.P.orbital k).comp (Submodule.inclusion tests))
  blocks : ∀ k, Y.TransferBlock k
  parts : ∀ δ l, Y.TensorPart δ.1 (Y.I.productE δ l).1
  remaining : Y.RemainingElliptic
  heights : A.G.toMultipleGroup.IsQuasiSplit → A.Z.HeightMaps (S \ A.V)
  normalization : A.G.toMultipleGroup.IsQuasiSplit →
    ∀ δ (k : ↥(A.Z.semisimpleFactors (S \ A.V))), k.val ∉ A.Z.unramifiedClasses A.V S →
      PlaceProjection.Regular.Normalization Y δ k

namespace RawFamilies

variable (H : X.RawFamilies) (hc : ConjugacyMeasureStatement.{u})
    (hcl : UnipotentClassStatement.{u}) (he : UnipotentLabelEquivalenceStatement.{u})
    (hl : UnipotentRawLiftsStatement.{u,v,w,r,u})
    (hf : UnipotentFactorizationStatement.{u,v,w,r,u})
    (hr : UnipotentRestrictionStatement.{u,v,w,r,u,u}) (ha : A ∈ X.cases)

include H hc hcl he hl hf hr ha in
theorem basisOfData {Y : A.Enlargement S} (D : X.BasisData Y) : X.ProductBasis Y := by
  let R := (H.pair hl hf hr ha (Y := Y) D.member (fun _ => 1)).R
  have hi := (H.source ha).independent hc (fun v => (Finset.mem_sdiff.mp v.property).2)
    Y.P.stabilizer D.tests Y.P.orbital D.measured
  exact H.productBasis ha hc D.tests D.measured D.blocks D.member
    (CoefficientCase.Enlargement.projects_of_remaining D.remaining hcl he R)
    (CoefficientCase.Enlargement.ordinaryProducts_of_tensorParts hi D.parts)
    (fun h => ⟨Y.regularProductsOfMeasures hc (D.heights h)
      fun δ k hk => (D.normalization h δ k hk).measures hc⟩)

/-- Use the same comparison of rational labels on each Levi of the
interval. Weights and stable coefficients are retained separately. -/
def productsOfData {L : X.LeviData A}
    {Y : A.Enlargement S} {Z : ∀ i, (L.L.levi i).M.Enlargement S}
    (D : X.BasisData Y) (E : ∀ i, X.BasisData (Z i))
    (weight : ∀ i, (L.L.levi i).M.Z.unramifiedClasses (L.L.levi i).M.V S → ℂ)
    (stable : ∀ i, (Z i).I.Stable → ℂ) : HeckeProducts L S where
  ambient := Y
  levi := Z
  full := H.basisOfData hc hcl he hl hf hr ha D
  sub i := H.basisOfData hc hcl he hl hf hr (L.member i) (E i)
  tests := D.tests
  localTests i := (E i).tests
  weight := weight
  stable := stable

end RawFamilies
end Langlands.Stabilization.Geometric.CoefficientSystem.Resolved
