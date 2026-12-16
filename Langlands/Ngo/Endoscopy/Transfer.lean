import Langlands.Ngo.Endoscopy.Stabilizer
import Langlands.Algebra.SemidirectCocycle
import Langlands.GroupScheme.SplitExistence.TorusAut

/-! # Transfer for endoscopic Weyl groups acting on their common split torus -/

noncomputable section

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard SemidirectProduct
open Langlands.GroupScheme.SplitExistence.ChevalleyData _root_.CategoryTheory

universe u v w t

/-- On the split torus the pullback on characters is the inverse of their left action. -/
def torusWeightAction (X : Type v) [AddCommGroup X] (k : Type v) [Field k] :
    (X ≃ₗ[ℤ] X) →* Aut (Tk (X := X) k) where
  toFun a := Aut.of (torusAut k a.symm.toAddEquiv)
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    exact congrArg Additive.ofMul (torusEnd_id (X := X) k)
  map_mul' a c := by
    apply Aut.ext
    apply Iso.ext
    exact congrArg Additive.ofMul (torusEnd_comp k a.symm.toAddMonoidHom c.symm.toAddMonoidHom).symm

variable (D : BasedDatum.{u,v,w}) {Γ : Type t} [Group Γ]

/-- The Weyl group extended along any based action. -/
abbrev WeylExtension (σ : Γ →* basedAutomorphisms D.datum D.base) :=
  D.datum.weylGroup ⋊[(outerWeylAction D).comp σ] Γ

/-- The action of this extension on the full root datum. -/
def extensionAut (σ : Γ →* basedAutomorphisms D.datum D.base) :
    WeylExtension D σ →* D.datum.Aut :=
  (extendedAut D).comp (SemidirectProduct.map (MonoidHom.id _) σ (fun _ => rfl))

/-- The action on the split torus with character lattice `D.X`. -/
def extensionTorus (σ : Γ →* basedAutomorphisms D.datum D.base) (k : Type v) [Field k] :
    WeylExtension D σ →* Aut (Tk (X := D.X) k) :=
  (torusWeightAction D.X k).comp ((RootPairing.Equiv.weightHom D.datum).comp (extensionAut D σ))

variable (κ : DualTorus D) (b : (kappaRootDatum D κ).Base) (ρ : Γ →* KappaPi0 D κ b)

/-- The source uses the based action of the endoscopic group. -/
abbrev EndoscopicExtension := WeylExtension (kappaDatum D κ b) ((kappaOH D κ b).comp ρ)

/-- The target uses the ambient based action and retains the same quotient. -/
abbrev AmbientExtension := WeylExtension D ((kappaOG D κ b).comp ρ)

theorem kappaWeyl_twisted (a : Γ) (u : (kappaRootDatum D κ).weylGroup) :
    kappaWeyl D κ (kappaAction D κ b (ρ a) u) =
      SemidirectCocycle.twisted ((kappaTheta D κ b).comp ρ) a (kappaWeyl D κ u) := by
  rw [kappaWeyl_conj, weylConj_extendedAut]
  rfl

/-- Transfer with the Weyl coordinate of the stabilizer lift. The identity map for
`ρ` gives the map on the full component model. -/
def kappaTransfer : EndoscopicExtension D κ b ρ →* AmbientExtension D κ b ρ :=
  SemidirectCocycle.transfer (ψ := (kappaAction D κ b).comp ρ) ((kappaTheta D κ b).comp ρ)
    (kappaWeyl D κ) (kappaWeyl_twisted D κ b ρ)

/-- Compatibility conditions for the transfer along a specified group homomorphism. -/
def KappaTransferLaws (D : BasedDatum.{u,v,w}) (κ : DualTorus D)
    (b : (kappaRootDatum D κ).Base) {Γ : Type t} [Group Γ] (ρ : Γ →* KappaPi0 D κ b) : Prop :=
  let F := kappaTransfer D κ b ρ
  Function.Injective F ∧
  (∀ u, F (inl u) = inl (kappaWeyl D κ u)) ∧
  (∀ z, (F z).right = z.right) ∧
  (∀ z, (F z).left = kappaWeyl D κ z.left * (kappaTheta D κ b (ρ z.right)).left) ∧
  (∀ z, let h := extensionAut (kappaDatum D κ b) ((kappaOH D κ b).comp ρ) z
        let g := extensionAut D ((kappaOG D κ b).comp ρ) (F z)
        h.weightEquiv = g.weightEquiv ∧ h.coweightEquiv = g.coweightEquiv) ∧
  ∀ (k : Type v) [Field k],
    extensionTorus (kappaDatum D κ b) ((kappaOH D κ b).comp ρ) k =
    (extensionTorus D ((kappaOG D κ b).comp ρ) k).comp F

/-- The canonical transfer is injective, restricts to the usual inclusion and
induces the identity on the common quotient. It agrees on both lattices and on
the split torus over every field. -/
def KappaTransferStatement : Prop :=
  ∀ (D : BasedDatum.{u,v,w}) (κ : DualTorus D) (b : (kappaRootDatum D κ).Base)
    (Γ : Type t) [Group Γ] (ρ : Γ →* KappaPi0 D κ b), KappaTransferLaws D κ b ρ

end Langlands.Ngo
