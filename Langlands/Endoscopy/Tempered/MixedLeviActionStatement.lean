import Langlands.Endoscopy.Classification.ResidualConstantTerm
import Langlands.Endoscopy.Tempered.SignedLeviWhittakerStatement
import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet PacketTable MeasureTheory HarmonicAnalysis BaseChange
open Whittaker
open scoped Classical TensorProduct
universe u v w i g r o a

namespace MixedLevi
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (p : B.ProperInduction x)
    (L : B.GeneralLinear)

abbrev space := ⨂[ℂ] j, L.factor (p.gl j)

/-- The entire GL product in the given proper induction. -/
abbrev blocks [∀ j, SecondCountableTopology (L.points (p.gl j))] : LocalGroup.{g} where
  X := p.GLProduct L
  haar := Measure.pi fun j => (L.group (B.C.dim (p.gl j))).haar
  identity := ⊤

variable {p L} {P : ParabolicModel (B.group x).X (p.Levi L)} {w : P.Lift}
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    (s : A (B.P p.residual).I) (ε : (B.group p.residual).X)

/-- Transport of the paired extension along the determinant partner, after
including the residual component in the representative. -/
def Compatible : Prop :=
  B.C.kind (B.P p.residual).group = .evenO →
    B.S.ComponentTests (B.P p.residual).group ∧
    B.S.component (B.P p.residual).group ε = (B.P p.residual).family.det s ∧
    ∃ (t : B.S.DetTwist (B.P p.residual).group) (a : t.PacketAction (B.packet p.residual)),
      ∀ j, let c := (B.packet p.residual).toSupport j
           let d := (B.packet p.residual).toSupport (a.perm j)
           ∃ e : (B.group p.residual).model c.val ≃ₗ[ℂ] (B.group p.residual).model d.val,
             (∀ y v, e (((B.group p.residual).model c.val).representation y v) =
               parityCharacter (B.S.component (B.P p.residual).group y) •
                 ((B.group p.residual).model d.val).representation y (e v)) ∧
             ∀ v, TensorProduct.map (LinearMap.id (R := ℂ) (M := space p L)) e.toLinearMap
               ((T c).extension v) = (T d).extension (TensorProduct.map LinearMap.id e.toLinearMap v)

/-- Weighted full Levi trace on a product test. The translation removes the
residual shift from the residual character. -/
def trace [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    (f : SchwartzBruhat (p.GLProduct L)) (h : SchwartzBruhat (B.group p.residual).X) : ℂ :=
  (↑(B.C.kind (B.P p.residual).group).index : ℂ)⁻¹ *
    ∑ j : (B.packet p.residual).Occ, B.sign p.residual j (B.P p.residual).sArthur *
      let c := (B.packet p.residual).toSupport j
      twistedDistribution ((blocks p L).haar.prod (B.group p.residual).haar)
        (p.inducing L c) (p.inducing_admissible L c) (T c).extension.toLinearMap
        (SchwartzBruhat.tensor f (Hecke.TestFunction.leftTranslate ε⁻¹ h))

end MixedLevi

open MixedLevi

set_option maxHeartbeats 2800000 in
/-- A detecting GL test and the supported residual identities suffice for
the actual action and the unrestricted product formula in a proper induction. -/
def MixedLeviActionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} (D : B.Transfers.{u,v,w,i,g,max g r,o,a})
    {x : Key K} (p : B.ProperInduction x) (L : B.GeneralLinear)
    [∀ j, SecondCountableTopology (L.points (p.gl j))]
    [SecondCountableTopology (B.group p.residual).X]
    (P : ParabolicModel (B.group x).X (p.Levi L)) (w : P.Lift)
    (T : ∀ c, ParabolicModel.Operator (p.inducing L c) w)
    (θ : p.GLProduct L ≃ₜ* p.GLProduct L) (ε : (B.group p.residual).X),
    (∀ m, w.act m = (θ m.1, ε * m.2 * ε⁻¹)) →
    let y := p.residual
    y.G.Smaller x.G ∧ (∀ j, B.C.dim (p.gl j) < x.G.degree) ∧
    (Nonempty (B.packet y).Occ → Nonempty (Extension θ.toMulEquiv (p.glModel L))) ∧
    ∀ (U : Extension θ.toMulEquiv (p.glModel L)) (s : A (B.P y).I),
      y.G.Tempered y.ψ → (B.P y).sArthur = 0 →
      (∀ z : Key K, z.G = y.G → z.G.Smaller x.G → z.G.Tempered z.ψ → D.ECR2 z) →
      MixedLevi.Compatible T s ε →
      let Φ := twistedDistribution (blocks p L).haar (p.glModel L) (p.glModel_admissible L)
        U.toLinearMap
      (∃ f, Φ f ≠ 0 ∧ ∀ h, B.S.Support (B.P y) s h →
        ∃ (n : ℕ) (k : Fin n → (D.E y s).Tests), ECR.Parabolic.MatchesSum (D.E y s) h k ∧
          (n ≠ 1 → ECR.Parabolic.TensorRelation (B.packet y) (D.E y s) n) ∧
          MixedLevi.trace T ε f h = Φ f * ∑ j, (D.E y s).value (k j)) →
      (∀ f h, MixedLevi.trace T ε f h = Φ f * B.S.distribution (B.P y) (B.packet y) s h) ∧
      ∀ k : (B.packet y).Occ, let c := (B.packet y).toSupport k
        (∀ j, (B.packet y).toSupport j = c → B.sign y j s = B.sign y k s) →
        let Q := B.sign y k s • TensorProduct.map U.toLinearMap
          (((B.group p.residual).model c.val).representation ε)
        (T c).extension.toLinearMap = Q ∧
        (∀ f g, ((T c).selfMap f).1.1 g = Q (((T c).normalized f).1.1 g)) ∧
        ∀ (H : Subgroup (B.group y).X) (ξ : H →* ℂˣ), SignedResidualGeneric B y D s ε H ξ →
        ∀ (N : Subgroup (p.Levi L)) (χ : N →* ℂˣ),
          (∀ h : H, ∃ a : N, a.val = (1,h.val) ∧ χ a = ξ h) →
          (∀ ℓ : Module.Dual ℂ (space p L),
            (∀ a : N, a.val.2 = 1 → ∀ v, ℓ (p.glModel L a.val.1 v) = (χ a : ℂ) * ℓ v) →
            ℓ.comp U.toLinearMap = ℓ) →
          ∀ Ω : functionals N χ (p.inducing L c), Ω.val.comp (T c).extension.toLinearMap = Ω.val

end Langlands.Endoscopy.Tempered

#check Langlands.Endoscopy.Tempered.MixedLeviActionStatement
