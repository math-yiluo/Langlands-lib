import Langlands.Endoscopy.CoTempered.StarPacketFamily

/-! # Ordinary parameters and packet marks after deletion of paired blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil StandardParameter Filter _root_.Topology
open scoped Classical

universe u g r i o t v k a l

/-- Tempered packet and parameter of the inducing standard module, before
inserting any central segment of the retained GL factor. -/
structure TemperedLabel {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    (B : PacketTable.{t,v,k,i,g,r,o} K) (x : Key K) (F : StarFactors.{u})
    (base : V ≃ₜ* localWeilGroup F.F) {K₁ : LocalGroup.{g}} (τ : K₁.Irr.{g,r}) where
  key : Key K
  same : x.G.SameFamily key.G
  temp : key.G.Tempered key.ψ
  occ : (B.packet key).Occ
  group : K₁ = B.group key
  label : HEq τ ((B.packet key).label occ)
  coord : StarCoordinates F key.G base
  φ : LRep nonarchimedean (weilSubgroup F.F F.E) key.G.degree
  parameter : ∃ ψ, aClassOf ψ = key.ψ.val ∧ ∀ w d z,
    Matrix.trace (ψ.val ((w,d),z)).val = Matrix.trace (φ.val (coord.move w,d)).val

/-- The smaller scalar datum with its ordinary parameter, the selected highly
non-tempered mark, and the comparison of the two equations. -/
def GoodPartMarkedStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x y z : Key K} {p : B.Presentation x}
    {q : B.Presentation y} {D : StarData.{u,g,r,i,o}} {T : StarKeyData D B p}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {N : p.Counts} {j : N.Occ}
    (Q : StarMarked R S T N j), BlockTraceCatalog B → GoodPart p q →
    y.G.SameFamily z.G → z.G.Tempered z.ψ →
    ∀ (C : GoodPartCoordinates D.factors T.base q z)
      (φ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) q.residual.G.degree)
      {M : q.Counts}, R.Realizes q M → ∀ (s : M.Occ) (c : (B.packet z).Occ),
    SamePairing B x y (N.matchOcc j) (M.matchOcc s) →
    SamePairing B T.τ z T.residualOcc c →
    ∀ (m P : HalfMultisegment Λ) {K₁ : LocalGroup.{g}} (τ₁ : K₁.Irr.{g,r})
      (L : TemperedLabel B q.residual D.factors T.base τ₁),
    Q.hnt.m₀ = m + P → S.IsStandardModule ((B.packet q.residual).label s.1) m τ₁ →
    S.HNTTempered Q.ρ D.factors.a D.factors.b τ₁ ((B.packet z).label c) →
    S.IsStandardModule (M.label _ s.2) (m.hnt Q.ρ D.factors.a D.factors.b) ((B.packet z).label c) →
    Realizes φ (⟨_, L.φ⟩ ::ₘ paired D.factors.lift (m.map fun t => ⟨_, Q.ordinary.segment t⟩)) →
    D.factors.ratio =ᶠ[𝓝[≠] 0] (C.factors φ).ratio →
    ∃ (X : StarData.{u,g,r,i,o}) (U : StarKeyData X B q) (Y : StarMarked R S U M s),
      X.factors = C.factors φ ∧ HEq U.base T.base ∧ U.τ = z ∧ HEq U.residualOcc c ∧
      Y.ρ = Q.ρ ∧ Y.hnt.m₀ = m ∧ Y.hnt.K₀ = K₁ ∧ HEq Y.hnt.τ₀ τ₁ ∧
      Y.ordinary.key = L.key ∧ HEq Y.ordinary.φ L.φ ∧ HEq Y.ordinary.weil Q.ordinary.weil ∧
      HEq Y.ordinary.segment Q.ordinary.segment ∧ D.ambientValue = X.ambientValue ∧
      (Odd D.b → D.residualValue = X.residualValue) ∧ (D.Equation ↔ X.Equation)

end Langlands.Endoscopy.CoTempered
