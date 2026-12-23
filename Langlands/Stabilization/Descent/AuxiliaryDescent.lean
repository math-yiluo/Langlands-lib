import Langlands.Stabilization.Descent.RegularInduction

/-! # From local induction and transfer identities to the vanishing of the inner sum -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Filter Topology Coefficient Endoscopy.Data Endoscopy.Parameter

variable {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]
  {s : LeviSeries F W} {V : Type*} [Fintype V] [DecidableEq V]

/-- The induction expansion and the comparison groups for the regular
orbital terms of MW VI.6.8. Each intermediate family can use its own
coordinates on the common set `P` of global parameters. -/
structure RegularExpansion (s : LeviSeries F W) (V : Type*) [Fintype V] where
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  I : V → Type
  [indices : ∀ v, Fintype (I v)]
  P : Type
  p : P → RegularInduction s.L s.a s.E E I
  diagram : (∀ v, I v) → ComponentDiagram V
  association : ∀ l, CentreAssociation (diagram l)
  [translations : ∀ l, Fintype (association l).translation.range]
  [families : ∀ l, Fintype (∀ v, (association l).Q v)]
  parameter : ∀ l, (association l).B ≃ P
  support : ∀ l, Function.HasFiniteSupport (fun x => (p x).grouped l)

attribute [instance] RegularExpansion.norm RegularExpansion.inner RegularExpansion.finite
  RegularExpansion.indices RegularExpansion.translations RegularExpansion.families

namespace RegularExpansion

variable (g : RegularExpansion s V)

/-- Contribution of the regular induced distribution, (1) on p. 720. -/
def value : ℂ := ∑ᶠ x, (g.p x).initial

/-- The local and global comparisons required on the invertible locus of
one intermediate family. They refer to the actual parameters of `p`. -/
def Transfers (l : ∀ v, g.I v) : Prop :=
  let c := g.diagram l
  let d := g.association l
  let data := fun x => (g.p (g.parameter l x)).data l
  let orbital := fun x v => (g.p (g.parameter l x)).orbital v (l v)
  ∀ x r, data x = some r → r.Regular → (∏ v, orbital x v) ≠ 0 →
    r.ProjectsTo c ∧ c.cover.range.relIndex c.first.ker ≠ 0 ∧
    (∀ v, (c.L₀ v).relIndex (c.L v) ≠ 0) ∧ Nonempty (∀ v, RootableBy (c.H₀ v) ℕ) ∧
    (∀ z : d.translation.range, ∃ t, data (z.val * x) = some t ∧ r.Corresponds t) ∧
    ∃ (o : RecollementOrbit.{0,0,0} d.translation.range)
      (S : Submodule ℂ (Module.Dual ℂ o.T)) (A : S →ₗ[ℂ] ℂ) (h : ∀ z, o.transport z ∈ S),
      d.CharacterFormula o ∧
      ∀ z : d.translation.range, ∏ v, orbital (z.val * x) v = A ⟨o.transport z, h z⟩

end RegularExpansion

namespace ArchimedeanExpansion

variable [Fintype s.Fixed] (a : ArchimedeanExpansion s V)

/-- Identification of the contributions of a regular test in VI.6.9 (3)
with the expression of VI.6.10 (1). The first embedding omits only zero
contributions, and the second omits only zero weighted test values. -/
def Realizes (r : a.Family) (t : torusFixed s.θ ⧸ a.common r)
    (b : ∀ x, a.L x → ℂ) (g : RegularExpansion s V) : Prop :=
  ∃ i : {x : s.Fixed // a.label r x = t} ↪ g.P,
    (∀ y, y ∉ Set.range i → (g.p y).initial = 0) ∧
    ∀ x, let p := g.p (i x)
         p.D = s.D (s.project x.val) ∧
         ∃ j : ↥p.upper ↪ a.L x.val,
           (∀ l, l ∉ Set.range j → (a.splitting x.val l).factor * b x.val l = 0) ∧
           ∀ Z, (a.splitting x.val (j Z)).factor = (p.outer Z.val).factor ∧
             b x.val (j Z) = ∏ v, p.induced v (Z.val v)

/-- Detection by regular tests near the translated distribution, with
local induction and transfer data for each such test. -/
def RegularTests (r : a.Family) (t : torusFixed s.θ ⧸ a.common r) (n : ℕ) : Prop :=
  ∃ (T : Type) (_ : AddCommGroup T) (_ : Module ℂ T) (δ : T →ₗ[ℂ] ℂ)
    (regular : Set (T →ₗ[ℂ] ℂ)) (φ : ∀ x, a.L x → T),
    (∀ x, a.label r x = t → ∀ l, δ (φ x l) = a.translated r n x l) ∧
    (∀ u, (∀ ν ∈ regular, ν u = 0) → δ u = 0) ∧
    ∀ ν ∈ regular, ∃ g : RegularExpansion s V,
      a.Realizes r t (fun x l => ν (φ x l)) g ∧ ∀ l, g.Transfers l

end ArchimedeanExpansion

/-- The regular orbital sum, the auxiliary sums detected by regular tests,
and the weighted inner sum of VI.6.6 under the indicated descent hypotheses. -/
def AuxiliaryDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]
    {s : LeviSeries F W} [Fintype s.Fixed] {V : Type*} [Fintype V] [DecidableEq V],
    barredCentreOrder s.E ≠ 0 →
    (∀ g : RegularExpansion s V, (∀ l, g.Transfers l) → g.value = 0) ∧
    ∀ a : ArchimedeanExpansion s V,
      (∀ r t n, a.RegularTests r t n → a.auxiliary r t (a.translated r n) = 0) ∧
      ((∀ r (x : s.Fixed), ∀ᶠ n in atTop, a.RegularTests r (a.label r x) n) →
        (∀ᶠ n in atTop, a.approximant n = 0) ∧ a.value = 0)

end Langlands.Stabilization.Descent
