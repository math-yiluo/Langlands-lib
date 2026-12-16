import Langlands.Ngo.Endoscopy.Transfer
import Langlands.AlgebraicGeometry.FiniteEtale.GeometricFiberFiniteProof
import Langlands.AlgebraicGeometry.FiniteEtale.Pullback
import Mathlib.Topology.LocallyConstant.Basic

/-! # Pointed endoscopic data and their monodromy -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.AlgebraicGeometry.FiniteEtale

universe u v w t s

/-- A lift of the prescribed outer monodromy, retaining the dual torus point.
The base on the subsystem records the restriction of both positive systems. -/
structure PointedDatum (D : BasedDatum.{u,v,w}) {Γ : Type t} [Group Γ] [TopologicalSpace Γ]
    (ρG : Γ →* basedAutomorphisms D.datum D.base) where
  κ : DualTorus D
  b : (kappaRootDatum D κ).Base
  positive : IsKappaBase D κ b
  ρκ : Γ →* KappaPi0 D κ b
  locallyConstant : IsLocallyConstant ρκ
  overG : (kappaOG D κ b).comp ρκ = ρG

namespace PointedDatum

variable {D : BasedDatum.{u,v,w}} {Γ : Type t} [Group Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms D.datum D.base} (d : PointedDatum D ρG)

/-- Endoscopic based datum with the induced positive roots. -/
abbrev H := kappaDatum D d.κ d.b

/-- Endoscopic outer monodromy. -/
def ρH : Γ →* basedAutomorphisms d.H.datum d.H.base := (kappaOH D d.κ d.b).comp d.ρκ

/-- Lift to the extended Weyl group of the ambient datum. -/
def θ : Γ →* ExtendedWeyl D := (kappaTheta D d.κ d.b).comp d.ρκ

theorem θ_right (g : Γ) : (d.θ g).right = ρG g := DFunLike.congr_fun d.overG g

theorem θ_fixes (g : Γ) : dualAction D (extendedAut D (d.θ g)) d.κ = d.κ :=
  (d.ρκ g).val.property

include d in
theorem ρG_locallyConstant : IsLocallyConstant ρG := by
  rw [← d.overG]
  exact d.locallyConstant.comp (kappaOG D d.κ d.b)

theorem ρH_locallyConstant : IsLocallyConstant d.ρH :=
  d.locallyConstant.comp (kappaOH D d.κ d.b)

theorem θ_locallyConstant : IsLocallyConstant d.θ :=
  d.locallyConstant.comp (kappaTheta D d.κ d.b)

/-- The common monodromy subgroup maps to both groups of based automorphisms. -/
abbrev monodromy := d.ρκ.range

instance [CompactSpace Γ] : Finite d.monodromy := d.locallyConstant.range_finite.to_subtype

include d in
theorem ρG_range [CompactSpace Γ] : (Set.range ρG).Finite := d.ρG_locallyConstant.range_finite

theorem ρH_range [CompactSpace Γ] : (Set.range d.ρH).Finite := d.ρH_locallyConstant.range_finite

/-- Restriction of a pointed datum along a continuous group homomorphism. -/
def restrict {Γ' : Type s} [Group Γ'] [TopologicalSpace Γ'] (f : Γ' →* Γ) (hf : Continuous f) :
    PointedDatum D (ρG.comp f) where
  κ := d.κ
  b := d.b
  positive := d.positive
  ρκ := d.ρκ.comp f
  locallyConstant := d.locallyConstant.comp_continuous hf
  overG := congrArg (fun a => a.comp f) d.overG

@[simp] theorem restrict_ρH {Γ' : Type s} [Group Γ'] [TopologicalSpace Γ']
    (f : Γ' →* Γ) (hf : Continuous f) : (d.restrict f hf).ρH = d.ρH.comp f := rfl

@[simp] theorem restrict_θ {Γ' : Type s} [Group Γ'] [TopologicalSpace Γ']
    (f : Γ' →* Γ) (hf : Continuous f) : (d.restrict f hf).θ = d.θ.comp f := rfl

end PointedDatum

section Scheme

variable {X X' : Scheme.{s}} {Ω : Type s} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ X)

/-- The étale fundamental group using geometric fibres of finite étale covers. -/
abbrev endoscopicPiOne := FundamentalGroup x (geometricFiberFinite x)

/-- Pointed data at a geometric point of a scheme. -/
abbrev SchemePointedDatum (D : BasedDatum.{u,v,w})
    (ρG : endoscopicPiOne x →* basedAutomorphisms D.datum D.base) := PointedDatum D ρG

/-- Pullback along a morphism preserving the given geometric point. -/
def SchemePointedDatum.pullback {D : BasedDatum.{u,v,w}}
    {ρG : endoscopicPiOne x →* basedAutomorphisms D.datum D.base}
    (d : SchemePointedDatum x D ρG) (f : X' ⟶ X) (x' : Spec (.of Ω) ⟶ X') (h : x' ≫ f = x) :
    SchemePointedDatum x' D (ρG.comp (fundamentalGroupMap f x' x h
      (geometricFiberFinite x') (geometricFiberFinite x))) :=
  d.restrict _ (continuous_fundamentalGroupMap f x' x h _ _)

end Scheme

end Langlands.Ngo
