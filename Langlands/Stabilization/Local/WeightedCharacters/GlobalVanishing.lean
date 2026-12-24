import Langlands.Stabilization.Local.WeightedCharacters.GlobalExpansion
import Langlands.Stabilization.Local.WeightedCharacters.PlaceVanishing

/-! # Vanishing of global endoscopic weighted characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Descent Coefficient Endoscopy.SimultaneousTransfer MeasureTheory GlobalWeights Classical Finset

universe u v w e x t r k b i a g y n

/-- One tensor in the induction expansion of (5), indexed by the upper
translates. Missing entries in the semi-global indexing have zero contribution. -/
inductive NonrelevantTensor {J : Type} (wt : J → ℂ) : (J → ℂ) → Prop where
  | atPlace {W : Type w} [Group W] [TopologicalSpace W]
      {ι : Type t} [Fintype ι] {V : ι → Type g} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)]
      {Λ : ι → Type x} [∀ v, Fintype (Λ v)] {Y : ι → Type b} {δ : (∀ v, Λ v) → ℝ}
      (D : PlaceCharacter.{u,v,g,w,r,i,b,t,x} W V Y δ) {H : Type a} [MeasurableSpace H]
      (μ : Measure H) (height : H → ∀ v, Y v) (f : D.A.Q) (z : D.Input)
      (pure : D.Factors f z) (compat : D.Compatible f) (conv : D.Converges μ height f)
      (induced : ∃ v, ∀ l h, (D.localAt v l).NonrelevantInduction.{u,v,g,r,i,b,e,y,n}
        (z v l) (height h v))
      (lift : J ↪ ↥D.P.S)
      (weights : ∀ j, wt j = (D.P.G (lift j)).weight D.P.M)
      (support : ∀ k, k ∉ Set.range lift →
        (D.P.G k).weight D.P.M * D.transferred μ height f k = 0) :
      NonrelevantTensor wt (fun j => D.transferred μ height f (lift j))
  | auxiliary {F : Type} [Field F] [NumberField F] {W : Type w} [Group W] [TopologicalSpace W]
      {s : LeviSeries F W} [Fintype s.Fixed] {ι : Type t} [Fintype ι] [DecidableEq ι]
      {V : ι → Type g} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)] {Y : ι → Type b}
      (D : AuxiliaryCharacter.{u,v,g,w,r,i,b,t} s V Y) {H : Type a} [MeasurableSpace H]
      (μ : Measure H) (height : H → ∀ v, Y v) (f : D.A.Q)
      (finite : barredCentreOrder s.E ≠ 0) (conv : ∀ j l, Integrable (D.term height f j l) μ)
      (realizes : ∀ᵐ h ∂μ, ∃ g : RegularExpansion s ι, D.Realizes height f h g ∧ ∀ l, g.Transfers l)
      (lift : J ↪ s.Fixed)
      (weights : ∀ j, wt j = (iLevi (s.D (s.project (lift j))) s.E : ℂ))
      (support : ∀ k, k ∉ Set.range lift →
        (iLevi (s.D (s.project k)) s.E : ℂ) * D.stable μ height f k = 0) :
      NonrelevantTensor wt (fun j => D.stable μ height f (lift j))

/-- X.4.9, the nonrelevant case of the first proposition and the proposition
for a datum corresponding to no Levi space. Only the dual Levi indices occur. -/
def GlobalVanishingStatement : Prop :=
  AuxiliaryDescentStatement.{w,t} →
  ∀ {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {Λ : Type x} [Fintype Λ]
    {C : GlobalParameter.{w,e,x,t,r}} {S : UnramifiedSystem T E Λ} {I : Type k}
    {W : Type w} [Group W] [TopologicalSpace W] {P : CentreTranslates W} {A : Tests.{u,v}}
    (D : GlobalExpansion.{u,v,w,e,x,t,r,i,a,w} S P A)
    (B : StableWeights.{w,e,x,t,r,k,b} C S I) (d : WeightTree I)
    (μ : ∀ l, Measure (Relative S l)), D.Converges B d μ →
    ∀ f, (∀ l z, ∀ᵐ h ∂μ l, (fun j : ↥(D.upper l z) => D.row l z h f j.val) ∈
      Submodule.span ℂ {r | NonrelevantTensor.{u,v,w,e,x,t,r,b,i,a,g,y,n}
        (fun j : ↥(D.upper l z) => (P.G j.val).weight (D.L l z)) r}) →
    (∀ l z, ∀ᵐ h ∂μ l, D.mid l z h f = 0) ∧ D.endoscopic B d μ f = 0

end Langlands.Stabilization.Local.WeightedCharacters
