import Langlands.Endoscopy.CoTempered.ChartCuts
import Langlands.Endoscopy.Parameter.HyperbolicPair

/-! # Intermediate parameters from a coherent block catalog -/
noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
universe u v w i g r o

namespace PacketCoordinates

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

/-- Increase the standard degree by twice the dimension of a GL factor. -/
def enlarge (G : Index (Quadratic W)) (d : ℕ) : Index (Quadratic W) :=
  match G with
  | .oddSO n => .oddSO (n+d)
  | .sp n => .sp (n+d)
  | .evenO n η h => .evenO (n+d) η (fun e => h (by omega))
  | .unitary E n => .unitary E (n+(d+d))

theorem enlarge_field (G : Index (Quadratic W)) (d : ℕ) : (enlarge G d).extension = G.extension := by
  cases G <;> rfl

/-- The source coordinates do not depend on the rank. -/
def enlargeSource (G : Index (Quadratic W)) (d : ℕ) :
    ASource nonarchimedean G.Weil → ASource nonarchimedean (enlarge G d).Weil := by
  cases G <;> exact id

/-- Conjugation on the standard Arthur source for the given family. -/
def familyConj (G : Index (Quadratic W)) : ConjugationData (ASource nonarchimedean G.Weil) :=
  match G with
  | .oddSO _ => .untwisted _
  | .sp _ => .untwisted _
  | .evenO _ _ _ => .untwisted _
  | .unitary E _ => quadraticAction E

/-- Compatibility of the catalog with the actual block characters, duality
and good types when the rank varies. -/
structure CatalogConditions (B : PacketTable.{u,v,w,i,g,r,o} K) : Prop where
  independent : ∀ (G : Index (Quadratic W)) (e : G.extension = K),
    LinearIndependent ℂ (fun b z => Matrix.trace ((B.block G e b).val z).val)
  stable : ∀ (G : Index (Quadratic W)) (e : G.extension = K) (d : ℕ) b z,
    Matrix.trace ((B.block (enlarge G d) ((enlarge_field G d).trans e) b).val
      (enlargeSource G d z)).val = Matrix.trace ((B.block G e b).val z).val
  dual : ∀ (G : Index (Quadratic W)) (e : G.extension = K) b, B.C.dualConj b = b →
    IsConjugateSelfDual (familyConj G) (B.block G e b).val
  good : ∀ (x y : Key K), x.G.SameFamily y.G → x.G.degree % 2 = y.G.degree % 2 →
    ∀ b, B.C.goodType (B.P x).group b ↔ B.C.goodType (B.P y).group b

end PacketCoordinates
open PacketCoordinates

/-- The intermediate key for any last-block cut in the given packet table. -/
def MiddleParametersStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K), (∀ x, B.Presents x) → CatalogConditions B →
    ∀ G : Index (Quadratic W), MiddleKeys B G

end Langlands.Endoscopy.CoTempered
