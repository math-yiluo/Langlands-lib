import Langlands.Endoscopy.CoTempered.MixedKeyNames
import Langlands.Endoscopy.CoTempered.StarMatchedRow

/-! # Common coordinates of the mixed scalar equation from the row labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical
universe u g r i o w t v k a l

namespace MixedScalar.Coordinates

variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {C : StarChain c.X.φ₀ c.X.p₀}

/-- The ordinary Weil representation at a segment label `δ` of `C.ρ` has the
single constituent `c.blocks.basis C.ρ`, by `StarRowLabels.ordinary`. -/
theorem source_of_labels (Z : StarRowLabels c) {δ : Λ} (hδ : Z.Z.f δ = C.ρ) :
    matrixConstituents (c.mark.ordinary.weil δ) = {c.blocks.basis C.ρ} :=
  hδ ▸ Z.ordinary δ

/-- `ofSource` at a segment label `δ` of `C.ρ` in the row labels `Z`. -/
def ofLabels (Z : StarRowLabels c) (names : MixedKeys.Names c)
    (tensor : MixedKeys.TensorTraces c names.block) (δ : Λ) (hδ : Z.Z.f δ = C.ρ)
    (pres : (L.table G.extension).Presents c.pres.residual)
    (infinitesimal : JacquetGamma.Infinitesimal c.X.D.factors) :
    Coordinates L c C :=
  ofSource names tensor δ (source_of_labels Z hδ) pres infinitesimal

end MixedScalar.Coordinates

/-- Common coordinates of the mixed scalar equation for a derivative chain `C`
of the row labels `Z`: from names whose blocks have the characters of the
tensor products `ρ_b ⊠ S_l ⊠ S_m`, a presentation of the residual key, the
infinitesimal Jacquet data of the inducing factors and a segment label of
`C.ρ`, there are coordinates with these names whose cuspidal label is a segment
label of `C.ρ`. -/
def StarRowCoordinatesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    {W : Type w} [DecidableEq W]
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))))
    (Z : StarRowLabels (L := L) (G := G) (A := A) c) (C : StarChain c.X.φ₀ c.X.p₀)
    (names : MixedKeys.Names c),
    MixedKeys.TensorTraces c names.block →
    (L.table G.extension).Presents c.pres.residual →
    JacquetGamma.Infinitesimal c.X.D.factors →
    (∃ δ, Z.Z.f δ = C.ρ) →
    ∃ X : MixedScalar.Coordinates L c C, X.names = names ∧ Z.Z.f X.b = C.ρ

end Langlands.Endoscopy.CoTempered
