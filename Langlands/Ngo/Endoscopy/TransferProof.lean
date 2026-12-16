import Langlands.Ngo.Endoscopy.Transfer

/-! # Compatibility of endoscopic transfer with the common split torus -/

noncomputable section

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard SemidirectProduct

universe u v w t

variable (D : BasedDatum.{u,v,w}) (κ : DualTorus D) (b : (kappaRootDatum D κ).Base)
  {Γ : Type t} [Group Γ] (ρ : Γ →* KappaPi0 D κ b)

/-- The Weyl factor of the component lift is part of the ambient action. -/
theorem kappaTransfer_lattices (z : EndoscopicExtension D κ b ρ) :
    let h := extensionAut (kappaDatum D κ b) ((kappaOH D κ b).comp ρ) z
    let g := extensionAut D ((kappaOG D κ b).comp ρ) (kappaTransfer D κ b ρ z)
    h.weightEquiv = g.weightEquiv ∧ h.coweightEquiv = g.coweightEquiv := by
  let a := kappaTheta D κ b (ρ z.right)
  let u := kappaWeyl D κ z.left
  let v : (kappaRootDatum D κ).weylGroup := z.left
  let p : basedAutomorphisms (kappaRootDatum D κ) b := kappaOH D κ b (ρ z.right)
  change (v.val * p.val).weightEquiv = (u.val * a.left.val * a.right.val).weightEquiv ∧
    (v.val * p.val).coweightEquiv = (u.val * a.left.val * a.right.val).coweightEquiv
  rw [mul_assoc]
  change (v.val * p.val).weightEquiv = (u.val * extendedAut D a).weightEquiv ∧
    (v.val * p.val).coweightEquiv = (u.val * extendedAut D a).coweightEquiv
  have hw : u.val.weightEquiv = v.val.weightEquiv :=
    weylInclusion_weight (kappaRootSubdatum D κ) z.left
  have hc : u.val.coweightEquiv = v.val.coweightEquiv :=
    weylInclusion_coweight (kappaRootSubdatum D κ) z.left
  have pw : p.val.weightEquiv = (extendedAut D a).weightEquiv :=
    kappaOH_weight D κ b (ρ z.right)
  have pc : p.val.coweightEquiv = (extendedAut D a).coweightEquiv :=
    kappaOH_coweight D κ b (ρ z.right)
  simp only [RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.weightEquiv_comp_toLin,
    RootPairing.Equiv.coweightEquiv_comp_toLin, hw, hc, pw, pc, and_self]

/-- The transfer preserves the quotient and agrees on the common split torus. -/
theorem kappaTransferStatement : KappaTransferStatement.{u,v,w,t} := by
  intro D κ b Γ _ ρ
  refine ⟨?_, ?_, fun _ => rfl, fun _ => rfl, kappaTransfer_lattices D κ b ρ, ?_⟩
  · intro z y h
    have hr : z.right = y.right := congrArg (fun x : AmbientExtension D κ b ρ => x.right) h
    have hl : kappaWeyl D κ z.left * (kappaTheta D κ b (ρ z.right)).left =
        kappaWeyl D κ y.left * (kappaTheta D κ b (ρ y.right)).left :=
      congrArg SemidirectProduct.left h
    rw [hr] at hl
    exact SemidirectProduct.ext (weylInclusion_injective (kappaRootSubdatum D κ)
      (mul_right_cancel hl)) hr
  · intro u
    apply SemidirectProduct.ext
    · change kappaWeyl D κ u * (kappaTheta D κ b (ρ 1)).left = kappaWeyl D κ u
      simp
    · rfl
  · intro k _
    apply MonoidHom.ext
    intro z
    exact congrArg (torusWeightAction D.X k) (kappaTransfer_lattices D κ b ρ z).1

end Langlands.Ngo
