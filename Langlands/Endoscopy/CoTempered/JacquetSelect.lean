import Langlands.Endoscopy.CoTempered.StarSelect

/-! # Selecting a smaller summand with the original tempered representation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open scoped Classical

universe u g r i o t v k a l

/-- When the inducing standard modules have the same tempered tail and the GL
parameters have the same two lengths and cuspidal line, select the smaller
highly non-tempered summand at the prescribed tempered packet member. -/
def JacquetSelectStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : J.Operators) {x : Key K} {p : B.Presentation x} (N : p.Counts), R.Realizes p N →
    ∀ {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (d : (B.packet p.residual).Occ)
      (A : StarInducing.{u,g,r,i,o,t,v,k} p) (Q : StarSource A S d),
      ExistenceInputs N S Q.ρ A.F.a A.F.b →
      ∀ (X : StarData.{u,g,r,i,o}) (ρ : Λ) (H : HNTRealization X S ρ),
      Q.ρ = ρ → A.F.a = X.factors.a → A.F.b = X.factors.b →
      (⟨B.group Q.key, (B.packet Q.key).label Q.occ⟩ : Σ L : LocalGroup.{g}, L.Irr.{g,r}) =
        ⟨H.K₀,H.τ₀⟩ →
      ∀ (z : Key K) (c : (B.packet z).Occ) (C : StarTempered A z),
      X.residual = StarMember.ofKey B z c → HEq X.eτ C.gen →
      ∃ (s : N.Summand ((B.packet p.residual).label d)) (D : StarData.{u,g,r,i,o})
        (T : StarKeyData D B p) (M : StarMarked R S T N ⟨d,s⟩),
        D.factors = A.F ∧ D.residual = X.residual ∧ HEq D.eτ X.eτ ∧
        T.j = A.j ∧ HEq T.base A.base ∧ T.τ = z ∧ HEq T.residualOcc c ∧
        M.ρ = Q.ρ ∧ M.hnt.m₀ = Q.m₀ ∧ M.ordinary.key = Q.key ∧ HEq M.ordinary.occ Q.occ ∧
        HEq M.ordinary.weil Q.weil ∧ HEq M.ordinary.segment Q.segment ∧
        ∀ s' : N.Summand ((B.packet p.residual).label d),
          S.Embeds (N.label _ s') (Q.m₀.hnt Q.ρ A.F.a A.F.b) ((B.packet z).label c) ↔ s' = s

end Langlands.Endoscopy.CoTempered
