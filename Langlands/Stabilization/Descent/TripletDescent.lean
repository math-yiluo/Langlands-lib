import Langlands.Stabilization.Descent.TripletSum
import Langlands.Stabilization.Descent.LeviParameterSum

/-! # The three presentations in the triplet comparison -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter Multiplicative Representation

/-- One outer summand in the last two presentations of MW VI.6.5. The
parameter family describes the ambient data at a fixed endoscopic Levi. -/
structure LeviSeries (F : Type) [Field F] [NumberField F] (W : Type*)
    [Group W] [TopologicalSpace W] where
  L : TwistedMatrixLGroup W
  R : TwistedMatrixLGroup W
  a : W → ComplexGL L.n
  b : W → ComplexGL R.n
  E : EndoscopicDatum R b
  B : GlobalData F E
  X : Type
  [add : AddCommGroup X]
  I : Type
  [finite : Finite I]
  ρ : Representation ℤ Gal(AlgebraicClosure F/F) X
  e : Module.Basis I ℤ X
  i : X →ₗ[ℤ] B.G.M
  injective : Function.Injective i
  equivariant : ∀ g x, i (ρ g x) = B.G.ρ g (i x)
  permuted : ∀ g j, ∃ k, ρ g (e j) = e k
  θ : Coinvariants ρ ≃ₗ[ℤ] Coinvariants ρ
  intertwines : ∀ x y, θ (Coinvariants.mk ρ x) = Coinvariants.mk ρ y →
    B.θ (B.G.splitMap (i x)) = B.G.splitMap (i y)
  S : Set ((Multiplicative (Coinvariants ρ) →* ℂˣ) ⧸ (torusDifference θ).range)
  D : S → EndoscopicDatum L a
  family : LeviParameterFamily B ρ i θ S D
  N : Subgroup (ComplexGL L.n)
  levi_le : R.dual.map family.ι ≤ N
  normalizes : N ≤ Subgroup.normalizer (R.dual.map family.ι : Set _)
  finiteWeyl : (R.dual.map family.ι).relIndex N ≠ 0

attribute [instance] LeviSeries.add LeviSeries.finite

namespace LeviSeries

variable {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]
  (s : LeviSeries F W)

/-- Twisted conjugacy parameters contributing to the second presentation. -/
abbrev Parameter := ↥s.S

/-- Change of representatives at a parameter. The two matrix embeddings
transport the subgroups entering the relative indices. The lattice maps
intertwine twists. The last conditions transport the component groups and
the kernels of localization in the Levi coefficient. -/
structure Transport (y : s.Parameter) (d : TripletBlock F W) where
  ambient : ComplexGL s.L.n →* ComplexGL d.L.n
  levi : ComplexGL s.R.n →* ComplexGL d.R.n
  inj : Function.Injective ambient
  injLevi : Function.Injective levi
  M : (s.R.dual.map s.family.ι).map ambient = d.R.dual.map d.ι
  N : s.N.map ambient = d.N
  G : (fixedG s.L).map ambient = fixedG d.L
  H : (fixedH (s.D y)).map ambient = fixedH d.D
  leviG : (fixedG s.R).map levi = fixedG d.R
  leviH : (fixedH s.E).map levi = fixedH d.E
  u : (s.family.A y).G.splitLattice ≃ₗ[ℤ] d.A.G.splitLattice
  v : s.B.G.splitLattice ≃ₗ[ℤ] d.B.G.splitLattice
  ambientTwist : ∀ x, u ((s.family.A y).θ x) = d.A.θ (u x)
  leviTwist : ∀ x, v (s.B.θ x) = d.B.θ (v x)
  aut : s.E.AutModDual ≃ₜ* d.E.AutModDual
  fixed : fixedG s.R ≃ₜ* fixedG d.R
  endoscopic : fixedH s.E ≃ₜ* fixedH d.E
  intersection : overlap s.E ≃ₜ* overlap d.E
  kernelG : kerOne s.B.G.ρ s.B.G.smooth ≃ kerOne d.B.G.ρ d.B.G.smooth
  kernelH : kerOne s.B.H.ρ s.B.H.smooth ≃ kerOne d.B.H.ρ d.B.H.smooth

/-- Fixed parameters contributing to the third presentation. -/
abbrev Fixed := ↥(torusParameter s.θ ⁻¹' s.S)

/-- Forget the choice of fixed lift. -/
def project (x : s.Fixed) : s.Parameter := ⟨torusParameter s.θ x.val, x.property⟩

/-- The coefficient of the whole inner sum in (2) and (3). -/
def weight : ℚ := mwCoefficient s.B / (s.R.dual.map s.family.ι).relIndex s.N

/-- Contribution at the chosen Levi in (2). -/
def primed (f : s.Parameter → ℂ) : ℂ :=
  (s.weight : ℂ) * ∑ᶠ y : s.Parameter, (iPrimeLevi (s.family.A y) s.B : ℂ) * f y

/-- Contribution at the chosen Levi in (3). -/
def unprimed (f : s.Parameter → ℂ) : ℂ :=
  (s.weight : ℂ) * ∑ᶠ x : s.Fixed, (iLevi (s.D (s.project x)) s.E : ℂ) * f (s.project x)

end LeviSeries

/-- MW VI.6.5 (1)–(3) for a finite family of classes with orbit presentations,
Levi parameter families and transport between the chosen representatives. -/
def TripletDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]
    {O I K : Type*} [Finite O] [Finite K] (d : O → TripletBlock F W)
    (s : K → LeviSeries F W) (p : I → O) (q : (Σ k, (s k).Parameter) → O)
    {Y : O → Type*} (r : ∀ o, {j // q j = o} → Y o),
    (∀ o, (d o).Presents {i // p i = o} (r o)) →
    (∀ k y, Nonempty ((s k).Transport y (d (q ⟨k, y⟩)))) →
    Finite I ∧ Finite (Σ k, (s k).Parameter) ∧ Finite (Σ k, (s k).Fixed) ∧
    ∀ f : O → ℂ,
      let first := ∑ᶠ i, ((d (p i)).firstWeight : ℂ) * f (p i)
      let second := ∑ᶠ k, (s k).primed (fun y => f (q ⟨k, y⟩))
      let third := ∑ᶠ k, (s k).unprimed (fun y => f (q ⟨k, y⟩))
      first = second ∧ second = third

end Langlands.Stabilization.Descent
