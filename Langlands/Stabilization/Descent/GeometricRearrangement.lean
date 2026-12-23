import Langlands.Stabilization.Descent.AuxiliaryDescent
import Langlands.Stabilization.Descent.ClassRegrouping

/-! # From the triplet expansion to the invariant sum in MW VI.6.11 -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Filter

/-- In a Weyl orbit of Levi subspaces, `H` is the Weyl group of the
Levi and `N` is the stabilizer of the chosen Levi. -/
structure LeviWeylOrbit where
  G : Type
  [group : Group G]
  [finite : Finite G]
  H : Subgroup G
  N : Subgroup G
  le : H ≤ N

attribute [instance] LeviWeylOrbit.group LeviWeylOrbit.finite

namespace LeviWeylOrbit

variable (w : LeviWeylOrbit)

abbrev Levis := w.G ⧸ w.N

/-- Relative Weyl denominator in the sum over representatives. -/
def denominator : ℕ := w.H.relIndex w.N

/-- The Weyl ratio in the sum over all Levi subspaces. -/
def total (f : w.Levis → ℂ) : ℂ :=
  ∑ᶠ l, (Nat.card w.H : ℂ) / Nat.card w.G * f l

end LeviWeylOrbit

variable {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]
  {K : Type*} {s : K → LeviSeries F W}

/-- Stable weighted terms on endoscopic classes before passing to the
ambient classes. The index `k` includes the nonrelevant data. -/
structure StableTerms (s : K → LeviSeries F W) where
  S : K → Type
  b : ∀ k, (s k).Parameter → S k → ℂ
  support : ∀ k y, Function.HasFiniteSupport (b k y)

namespace StableTerms

variable (u : StableTerms s)

/-- Realization in the splitting and limit formula at each source class
of a datum to which VI.6.6 is to be applied. -/
def VanishingData (V : Type*) [Fintype V] (k : K) [Fintype (s k).Fixed] : Prop :=
  barredCentreOrder (s k).E ≠ 0 ∧
  ∀ o : u.S k, ∃ a : ArchimedeanExpansion (s k) V,
    (∀ x, u.b k ((s k).project x) o =
      ∑ l, (a.splitting x l).factor * ∏ v, a.orbital x l v) ∧
    ∀ r (x : (s k).Fixed), ∀ᶠ n in atTop, a.RegularTests r (a.label r x) n

/-- For a Levi that occurs in the original group, `J` indexes its
relevant endoscopic data. `t` and `a` are supplied distribution values. -/
structure RelevantLevi (u : StableTerms s) where
  orbit : LeviWeylOrbit
  J : Type
  [finite : Fintype J]
  k : J → K
  index : ∀ j, ((s (k j)).R.dual.map (s (k j)).family.ι).relIndex (s (k j)).N =
    orbit.denominator
  C : Type
  A : Type
  [add : AddCommGroup A]
  [module : Module ℂ A]
  p : ∀ j, ClassCorrespondence (u.S (k j)) C
  t : ∀ j, u.S (k j) → A
  a : C → A
  I : A →ₗ[ℂ] ℂ

attribute [instance] RelevantLevi.finite RelevantLevi.add RelevantLevi.module

namespace RelevantLevi

variable {u : StableTerms s} (m : RelevantLevi u)

/-- Unmatched classes, comparison of weighted terms as in VI.4.6,
and the coefficient identity of VI.5.4 at this Levi. -/
def Comparison [∀ k, Fintype (s k).Fixed] : Prop :=
  (∀ j o, (m.p j).target o = none → m.t j o = 0) ∧
  (∀ j o, let z := s (m.k j)
          ∑ x : (s (m.k j)).Fixed, (iLevi (z.D (z.project x)) z.E : ℂ) *
            u.b (m.k j) (z.project x) o = m.I (m.t j o)) ∧
  ∀ c, weightedClassSum (fun j => s (m.k j)) m.p m.t c = m.a c

/-- The invariant sum at a representative of the Weyl orbit. -/
def invariant : ℂ := ∑ᶠ c, m.I (m.a c)

end RelevantLevi
end StableTerms

/-- The change of summation of VI.6.11 with its orbit, transfer, and
local comparison hypotheses explicit. -/
def GeometricRearrangementStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]
    {O I K M V : Type*} [Finite O] [Fintype K] [Fintype M] [Fintype V]
    (d : O → TripletBlock F W) (s : K → LeviSeries F W) [∀ k, Fintype (s k).Fixed]
    (p : I → O) (q : (Σ k, (s k).Parameter) → O)
    {Y : O → Type*} (r : ∀ o, {j // q j = o} → Y o),
    (∀ o, (d o).Presents {i // p i = o} (r o)) →
    (∀ k y, Nonempty ((s k).Transport y (d (q ⟨k, y⟩)))) →
    ∀ (f : O → ℂ) (w : I → LeviWeylOrbit) (left : ∀ i, (w i).Levis → ℂ)
      (u : StableTerms s) (L : M → u.RelevantLevi)
      (right : ∀ m, (L m).orbit.Levis → ℂ),
      (∀ i, let a := d (p i)
            (a.E.dual.map a.ι).relIndex (a.T ⊓ a.D.dual) = (w i).denominator) →
      (∀ i l, left i l = f (p i)) →
      (∀ k y, f (q ⟨k, y⟩) = ∑ᶠ o, u.b k y o) →
      Function.Injective (fun z : Σ m, (L m).J => (L z.1).k z.2) →
      (∀ k, (∀ m j, (L m).k j ≠ k) → u.VanishingData V k) →
      (∀ m, (L m).Comparison) →
      (∀ m l, right m l = (L m).invariant) →
      Finite I ∧ (∀ m, Function.HasFiniteSupport (fun c => (L m).I ((L m).a c))) ∧
      (∑ᶠ i, (mwCoefficient (d (p i)).A : ℂ) * (w i).total (left i)) =
        ∑ m, (L m).orbit.total (right m)

end Langlands.Stabilization.Descent
