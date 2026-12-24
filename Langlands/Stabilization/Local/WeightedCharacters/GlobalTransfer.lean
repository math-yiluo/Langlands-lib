import Langlands.Stabilization.Local.WeightedCharacters.GlobalExpansion
import Langlands.Stabilization.Local.WeightedCharacters.SemiGlobalTransfer

/-! # Global transfer of weighted characters for a relevant datum -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy Endoscopy.Data Endoscopy.Parameter Endoscopy.SimultaneousTransfer Coefficient
open MeasureTheory Filter GlobalWeights Classical Finset
open scoped _root_.Topology

universe u v w e x t r k b i a g c d y n p q

/-- The trivial datum, or the inclusion through a relevant unramified
endoscopic extension on the given Frobenius representatives. -/
inductive ParameterImage (C : GlobalParameter.{w,e,x,t,r}) (M : Elliptic C.W) where
  | trivial (model : M.L = (C.S.model C.i).R) (full : M.D.dual = M.L.dual)
  | inclusion (j : C.J) (x : FrobeniusFamily C.Fr (C.S.model j).R)
      (U : SphericalTransfer (C.S.model j) (C.S.model C.i))
      (finite : barredCentreOrder U.E ≠ 0)
      (datum : M = ⟨_, _, U.E, U.elliptic, finite⟩)
      (relevant : C.S.relevant j C.i U) (unramified : ∀ v, C.S.unramified j C.i U v)
      (compat : U.Matches x C.c)

def ParameterImage.target {C : GlobalParameter.{w,e,x,t,r}} {M : Elliptic C.W} :
    ParameterImage C M → GlobalParameter.{w,e,x,t,r}
  | .trivial _ _ => C
  | .inclusion j x U _ _ hr hu hm =>
    { C with i := j, c := x, quasi := .transfer U hr hu hm C.quasi }

/-- Realization of the lower index in the two fixed centres of X.4.1. -/
def LowerCoordinates {W : Type w} [Group W] [TopologicalSpace W] (M L : Elliptic W)
    (index : ℕ) : Prop :=
  ∃ ι : ComplexGL M.L.n →* ComplexGL L.L.n, Function.Injective ι ∧ Continuous ι ∧
    (∀ x ∈ M.D.group, (ι x.1, x.2) ∈ L.D.group) ∧
    HasFixedCentreCoordinates ι (twistFixed M.L) (twistFixed L.L) ∧
    HasFixedCentreCoordinates ι (fixedH M.D) (fixedH L.D) ∧
    let T := (neutral (twistFixed M.L)).map ι
    (center L.L.toMatrixLGroup ⊓ T).relIndex (centreH L.D ⊓ T) = index

/-- Realization of the induced characters in (5) by semi-global families.
Limits on the endoscopic side are taken separately for each ambient datum. -/
structure UpperTransfer {J : Type} {A : Tests.{u,v}} (wt : J → ℂ) (row : A.Q → J → ℂ)
    (R : A.Q →ₗ[ℂ] ℂ) where
  σ : Type p
  [finite : Fintype σ]
  regular : Set (σ → ℂ)
  dense : 0 ∈ closure regular
  κ : Type q
  [tensors : Fintype κ]
  Q : κ → PlaceComparison.{u,v,g,w,r,i,a,b,c,d,e,y,n,p,q,t,x} A regular
  coeff : κ → ℂ
  unitary : ∀ m, (Q m).UnitaryCentre
  reindex : ∀ m, J ≃ ↥(Q m).D.P.S
  weights : ∀ m j, wt j = ((Q m).D.P.G (reindex m j)).weight (Q m).D.P.M
  stable : ∀ f j, Tendsto (fun z => ∑ m, coeff m * (Q m).D.transferred (Q m).μ
    (fun h v => (z, (Q m).height h v)) ((Q m).tgt f) (reindex m j))
      (𝓝[regular] 0) (𝓝 (row f j))
  ordinary : PlaceComparison.Extends regular (fun z f => ∑ m, coeff m * (Q m).ordinary z f) R

attribute [instance] UpperTransfer.finite UpperTransfer.tensors

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type x} {S : UnramifiedSystem T E Λ} {C : GlobalParameter.{w,e,x,t,r}}
    {P : CentreTranslates C.W} {A : Tests.{u,v}}

/-- Single-block identities on each imaginary quotient, for all the Levis
used in descent to that quotient. -/
def GlobalWeights.Matches (O : GlobalWeights.{w,e,x,t,r,k,b} C S)
    {C' : GlobalParameter.{w,e,x,t,r}} (B : StableWeights.{w,e,x,t,r,k,b} C' S O.I)
    [MeasurableSpace E] (μ : ∀ l, Measure (Relative S l)) : Prop :=
  ∀ l i m, ∀ᵐ h ∂μ l, (O.blocks i m).value (O.axis h.val) = S.transfer (B.leaf h.val i) m

/-- Mœglin–Waldspurger X.4.9, first proposition, relevant case. -/
def GlobalTransferStatement : Prop :=
  ∀ {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Λ : Type x} [Fintype Λ]
    {C : GlobalParameter.{w,e,x,t,r}} {S : UnramifiedSystem T E Λ}
    {P : CentreTranslates C.W} {A : Tests.{u,v}}
    (D : GlobalExpansion.{u,v,w,e,x,t,r,i,a,w} S P A) (X : ParameterImage C P.M)
    (O : GlobalWeights.{w,e,x,t,r,k,b} X.target S) (B : StableWeights.{w,e,x,t,r,k,b} C S O.I)
    (μ : ∀ l, Measure (Relative S l)) (R : ∀ l, Relative S l → InducedRow.{u,v,x} A),
    S.Compatible → O.Matches B μ → D.Converges B O.tree μ →
    (∀ l z, LowerCoordinates P.M (D.L l z)
      ((S.A l).relIndex ((S.D l z.val).subgroupOf T))) →
    (∀ l z, ∀ᵐ h ∂μ l, Nonempty (UpperTransfer.{u,v,w,e,x,t,r,b,i,a,g,c,d,y,n,p,q}
      (fun j : ↥(D.upper l z) => (P.G j.val).weight (D.L l z))
      (fun f j => D.row l z h f j.val) (R l h).invariant)) →
    ∀ f, D.endoscopic B O.tree μ f = O.ordinary μ R f

end Langlands.Stabilization.Local.WeightedCharacters
