import Langlands.Endoscopy.Generic.TableRestriction
import Langlands.Endoscopy.Generic.ClassicalComparison

/-! # Coordinates for arbitrary Whittaker normalizations at a classical table entry -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis ClassicalPacket
open scoped Classical

universe u v w i g r o j b h z e

/-- Branching on the fibre of a connected member, with the automorphism
of the identity component fixed in advance for all fibres. -/
def FibreRestriction (L : LocalGroup.{g}) (k : ECR.Kind) {J : Type o}
    (p : J → LocalGroup.Irr.{g,r} L)
    {V : Type z} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ L.identity.toSubgroup V)
    (ν : Measure L.identity.toSubgroup) (c : L.identity.toSubgroup ≃ₜ* L.identity.toSubgroup) : Prop :=
  let H := L.identity.toSubgroup
  let ρ := fun a => (L.model (p a)).representation
  let τ := fun a => (ρ a).comp H.subtype
  (k ≠ .evenO → Subsingleton J ∧ ∀ a, Nonempty (σ.Equiv (τ a))) ∧
  (k = .evenO → ∃ ε : L.X,
    ε ∉ H ∧ ε * ε = 1 ∧ (∀ x : L.X, x ∈ H ∨ ∃ y : H, x = ε * y) ∧
    (∀ y : H, (y : L.X) * ε = ε * (c y : L.X)) ∧ MeasurePreserving c ν ν ∧
    Function.Injective p ∧
    (∀ a, ∃ t : σ.IntertwiningMap (τ a), t ≠ 0) ∧
    ∀ a, ∃ d, ∃ e : Representation.Equiv (τ a) (τ d), ∀ v, e (ρ a ε v) = -ρ d ε (e v))

/-- Surjectivity on connected occurrences and coordinates realizing the
averaged character formula, including the even orthogonal case. -/
def TableCoordinatesStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (X : ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j,b,h,z,e} F B.S (B.P x))
    (w' : WhittakerDatum F X.G), Function.Surjective (X.full w').pairing →
    Function.Surjective (X.labels w').ρ ∧
    ∀ (β : X.G ≃ₜ* (B.group x).identity.toSubgroup),
      X.μ.map β = (B.group x).haar.comap ((↑) : (B.group x).identity.toSubgroup → (B.group x).X) →
    ∀ (c : X.G ≃ₜ* X.G), Function.Involutive c →
      (∀ a, FibreRestriction (B.group x) (B.C.kind (B.P x).group)
        (fun d : {d : (X.full w').Occ // (X.labels w').ρ d = a} => (X.full w').label d.val)
        ((X.Q.π a).comp β.symm.toMonoidHom) (X.μ.map β) ((β.symm.trans c).trans β)) →
      ∃ U : Coordinates X w', U.β = β.toEquiv ∧ U.lift = tableConnectedTest B x β ∧ U.c = c

end Langlands.Endoscopy.Generic
