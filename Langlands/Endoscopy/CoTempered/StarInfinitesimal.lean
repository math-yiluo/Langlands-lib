import Langlands.Endoscopy.CoTempered.StarPresentationField
import Langlands.Endoscopy.CoTempered.JacquetHead
import Langlands.Endoscopy.CoTempered.JacquetScaling
import Langlands.Endoscopy.Parameter.CompleteReducibilityStatement

/-! # Infinitesimal parameters on the original inducing packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l s

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}

/-- The contribution of the GL lines and their opposite blocks on the
norm diagonal, with the multiplicities of the inducing multisegment. -/
def StarPlace.increment (P : StarPlace.{u,t} V) (S : StandardModules.{g,r,l} Λ)
    (seg : ∀ b : HalfSegment Λ, LRep nonarchimedean (weilSubgroup P.F P.E) (S.size b))
    (m : HalfMultisegment Λ) (w : weilSubgroup P.F P.E) : ℂ :=
  ((paired P.lift (m.map fun b => ⟨_,seg b⟩)).map fun b =>
    character b.2 (w,(artinNorm P.F P.E).diagonal w)).sum

/-- A trace on cuspidal supports, evaluated at a Weil element. It is
preserved by the Aubert permutation, reads the norm diagonal on tempered
packets and adds the paired GL contribution on quotients of inductions. -/
structure StarCuspidalTrace (J : B.Duality) (P : StarPlace.{u,t} V)
    (S : StandardModules.{g,r,l} Λ)
    (seg : ∀ b : HalfSegment Λ, LRep nonarchimedean (weilSubgroup P.F P.E) (S.size b)) where
  value : TableIrr B → weilSubgroup P.F P.E → ℂ
  dual : ∀ H π, value ⟨H,J.dual H π⟩ = value ⟨H,π⟩
  tempered : ∀ x : Key K, x.G.Tempered x.ψ → ∀ j : (B.packet x).Occ,
    ∀ (e : x.G.Weil ≃ₜ* ↥(weilSubgroup P.F P.E)), (∀ w, (e w).val = P.base (ground x.G w)) →
    ∀ ψ, aClassOf ψ = x.ψ.val → ∀ w : x.G.Weil,
    let d := (artinNorm P.F P.E).diagonal (e w)
    value ⟨(B.P x).group,(B.packet x).label j⟩ (e w) = Matrix.trace (ψ.val ((w,d),d)).val
  quotient : ∀ (H H' : B.C.G) (π : B.S.Irr H) (τ : B.S.Irr H') (m : HalfMultisegment Λ)
    (I : S.Induced (B.Y.group H) (B.Y.group H') m)
    (q : (I.ind τ).IntertwiningMap (((B.Y.group H).model π).representation)),
    Function.Surjective q → ∀ w, value ⟨H,π⟩ w = value ⟨H',τ⟩ w + P.increment S seg m w

/-- Compare the inducing parameter with the ordinary parameter of its
standard module, before any derivative or change of rank. -/
def StarInfinitesimalStatement : Prop :=
  CompleteReducibilityStatement.{u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {x : Key K} {p : B.Presentation x} {N : p.Counts} {y : N.Occ}
    {X : StarData.{u,g,r,i,o}} {T : StarKeyData X B p} (H : StarMarked R S T N y)
    {I : InfinitesimalData.{t,v,k,s} B.C} (Z : B.AubertRow I p.residual) (D : B.Duality),
    Z.Assigned D → ∀ A : StarCommonField.{u,g,r,i,o,t,v,k,l} B S, A.domain R H →
    StarCuspidalTrace D A.P S A.E.segment → JacquetGamma.Infinitesimal X.factors

end Langlands.Endoscopy.CoTempered
