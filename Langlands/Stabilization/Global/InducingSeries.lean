import Langlands.Stabilization.Global.HeckeSupplementary

/-! # Restricting the ordinary inducing blocks to finitely many outer orbits -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Analysis.OperatorIdeals Langlands.Endoscopy.Tempered
open Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace Langlands.Stabilization.Global
universe u i s h v w t o p y b l z

/-- A collection of ordinary inducing blocks with integral composition
multiplicities. Each outer translate has a specific essential lift, with
no repetitions modulo the centre and conjugacy except for stabilizers. -/
structure InducingSeries {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} {I : Type t} (T : I → LiftedTrace.{y} M Q)
    (U : Submodule ℂ (H → ℂ)) where
  ideal : TestIdeal U
  J : Type
  π : J → TestAction.{z} M U
  core : ∀ j, TestCore ideal (π j)
  disjoint : Pairwise fun j k => ¬ Nonempty ((core j).V ≃ₗ[ideal.A] (core k).V)
  B : Type
  block : B → InducingBlock.{b,l} M U
  head : (Σ a, (block a).Label) ↪ J
  weight : J → ℝ
  mult : (Σ a, (block a).Label) → J →₀ ℕ
  diagonal : ∀ a, mult a (head a) = 1
  lower : ∀ a j, mult a j ≠ 0 → j ≠ head a → weight j < weight (head a)
  composition : ∀ a r f, (block a).standard r f =
    ∑ j ∈ (mult ⟨a,r⟩).support, (mult ⟨a,r⟩ j : ℂ) * operatorTrace ((π j).act f)
  Ω : Type
  [outer : Fintype Ω]
  [nonempty : Nonempty Ω]
  action : Ω → H ≃ₜ* H
  symmetric : ∀ f : U, (fun x => (Fintype.card Ω : ℂ)⁻¹ * ∑ ω, f.val (action ω x)) ∈ Q
  row : I → Ω → Σ a, (block a).total.extension
  essential : ∀ i ω, let r := row i ω
    RGroup.Essential (block r.1).total.Z (block r.1).total.χ r.2
  distinct : ∀ i ω j ν a (r s : (block a).total.extension),
    row i ω = ⟨a,r⟩ → row j ν = ⟨a,s⟩ →
    ∀ c : (block a).total.Z, IsConj r (c.val * s) → i = j ∧ r = s
  transport : ∀ i ω, let r := row i ω
    (T i).Transport (block r.1).total r.2 (action ω) 1

attribute [instance] InducingSeries.outer InducingSeries.nonempty

/-- Finite selections from the given local triple basis admit the ordinary
inducing models used for interpolation, including the composition factors. -/
def InducingSeriesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {D : HeckeData F G} {A : FamilySystem.{u,i,0} D L a}
    {C : ComponentTerms.{s,h}} {P : PlaceExpansion.{s,h,v,w,t,o,p} C} {q : Place F} {e : A.E}
    (Y : FamilySystem.AtPlace.{u,i,0,s,h,v,w,t,o,p,y} A e q P)
    (U : Submodule ℂ (PlaceGroupPoints F (A.group e) q → ℂ)),
    Nonempty (InducingSeries.{t,y,b,l,z} Y.basis U) →
    Y.Inducing.{u,i,s,h,v,w,t,o,p,y,b,l,z}

end Langlands.Stabilization.Global
