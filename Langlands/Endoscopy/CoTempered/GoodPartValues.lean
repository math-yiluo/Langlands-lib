import Langlands.Endoscopy.CoTempered.GoodPart
import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Endoscopy.Parameter.TemperedProduct

/-! # The two marked character values under deletion of bad pairs -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Filter _root_.Topology
open scoped Classical

universe u g r i o t v k

/-- The block labels are classes of irreducible Arthur representations over
one coefficient field. Test their characters in the common Weil coordinates. -/
def BlockTraceCatalog {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    (B : PacketTable.{t,v,k,i,g,r,o} K) : Prop :=
  ∀ (x y : Key K) (a b : B.C.Block), a = b ↔
    ∀ w w', ground x.G w = ground y.G w' → ∀ d z,
      Matrix.trace ((B.block x.G x.field_eq a).val ((w,d),z)).val =
        Matrix.trace ((B.block y.G y.field_eq b).val ((w',d),z)).val

/-- Transfer of the scalar test for a fixed distinguished GL block. In the
length-one case one can also compare the two values in the original packet
calculation without forming a smaller induction. -/
def GoodPartValuesStatement : Prop :=
  (∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    (B : PacketTable.{t,v,k,i,g,r,o} K), BlockTraceCatalog B →
    ∀ {D : StarData.{u,g,r,i,o}} {x : Key K} {p : B.Presentation x} (T : StarKeyData D B p),
    (∀ {D' : StarData.{u,g,r,i,o}} {y : Key K} {q : B.Presentation y} (U : StarKeyData D' B q),
      GoodPart p q → SamePairing B x y T.ambientOcc U.ambientOcc →
      (Odd D.b → SamePairing B T.τ U.τ T.residualOcc U.residualOcc) →
      D.b = D'.b ∧ D.ambientValue = D'.ambientValue ∧
      (Odd D.b → D.residualValue = D'.residualValue) ∧
      (D.factors.ratio =ᶠ[𝓝[≠] 0] D'.factors.ratio → (D.Equation ↔ D'.Equation))) ∧
    (D.b = 1 → SamePairing B x T.τ T.ambientOcc T.residualOcc →
      D.ambientValue = D.residualValue ∧
      (D.factors.ratio =ᶠ[𝓝[≠] 0] (fun _ => 1) → D.Equation))) ∧
  ∀ D : StarData.{u,g,r,i,o}, D.b = 1 → D.factors.n = 0 →
    D.ambient = D.residual → HEq D.su D.eτ → D.Equation

end Langlands.Endoscopy.CoTempered
