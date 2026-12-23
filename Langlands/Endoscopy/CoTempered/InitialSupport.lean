import Langlands.Endoscopy.CoTempered.StarInfinitesimal
import Langlands.Endoscopy.CoTempered.InitialLanglands
import Langlands.Endoscopy.Parameter.WeilTrace

/-! # Residual support from the infinitesimal parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter MainDiagram
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o t v k l
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}

namespace InitialSupport
variable (M : StarFieldModels P B)

/-- The infinitesimal multiset of the whole parameter, including both
halves of any paired part. -/
def weights (x : Key K) : Multiset P.Label :=
  (B.P x).blocks.bind fun b => infinitesimalClasses (aClassOf (M.rep b))

/-- Two tempered blocks which share a Weil constituent on the norm
diagonal have the same possible signs of invariant pairings. -/
def Parity : Prop :=
  ∀ b c, B.C.arthurDim b = 1 → B.C.arthurDim c = 1 →
    ∀ ρ ∈ infinitesimalClasses (aClassOf (M.rep b)),
      ρ ∈ infinitesimalClasses (aClassOf (M.rep c)) → ∀ ε,
      HasParity (((weilAction P.lift).prodTrivial SL₂).prodTrivial SL₂) (M.rep b).val ε →
      HasParity (((weilAction P.lift).prodTrivial SL₂).prodTrivial SL₂) (M.rep c).val ε

end InitialSupport

open InitialSupport InitialLanglands

/-- Residual containment on the diagonal and good tempered residual
support for the duals of good tempered occurrences. -/
def InitialSupportStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V}
    {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (M : StarFieldModels P B)
    (D : B.Duality) (U : Equiv.Perm (TableIrr B))
    (seg : ∀ b : HalfSegment Λ, LRep nonarchimedean (weilSubgroup P.F P.E) (S.size b)),
    JacquetHead.Action D U → StarCuspidalTrace D P S seg →
    (∀ x, B.Presents x) →
    (∀ x : Key K, ∃ e : x.G.Weil ≃ₜ* ↥(weilSubgroup P.F P.E),
      ∀ w, (e w).val = P.base (ground x.G w)) →
    (∀ (σ : TableOcc B) (y : Key K), y.G.Tempered y.ψ → ∀ j : (B.packet y).Occ, ∀ m,
      Standard S (U.symm σ.code) m ⟨(B.P y).group,(B.packet y).label j⟩ →
      weights M y ≤ weights M σ.key) ∧
    (Parity M →
      (∀ σ : TableOcc B, ∃ m, ∃ x : TableIrr B, Standard S (U.symm σ.code) m x ∧
        M.sign σ.code.1 = M.sign x.1) →
      (∀ x : TableIrr B, (B.Y.group x.1).Tempered x.2 →
        ∃ y : Key K, y.G.Tempered y.ψ ∧ ∃ j : (B.packet y).Occ,
          x = ⟨(B.P y).group,(B.packet y).label j⟩) →
      ∀ σ : TableOcc B, Supported S (U.symm σ.code))

end Langlands.Endoscopy.CoTempered
