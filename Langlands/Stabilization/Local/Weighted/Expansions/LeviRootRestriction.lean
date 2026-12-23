import Langlands.Stabilization.Local.Weighted.Expansions.LiftWeight
import Langlands.Stabilization.Local.Weighted.Expansions.DiagramRoots

/-! # Root and lattice restriction to complementary Levi spaces -/

noncomputable section
open Classical Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

/-- Character restriction from the smaller Levi to the intermediate one.
The Euclidean realization `f` identifies roots with positive multiples of
their pairing-one coroots. Characters trivial on the intermediate split
component have zero projection on its relative space. -/
structure LeviRootRestriction (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (I K : Type) [Fintype K] where
  aG : Submodule ℝ E
  aR : Submodule ℝ E
  aM : Submodule ℝ E
  hGM : aG ≤ aM
  hMR : aM ≤ aR
  M : K → I → ℤ
  S : Finset (K → ℤ)
  T : Finset (I → ℤ)
  nonzero : 0 ∉ S
  b : (K → ℤ) → E
  f : (K → ℝ) →ₗ[ℝ] E
  inj : Function.Injective f
  realizes : ∀ β ∈ S, b β ∈ aR ⊓ aGᗮ ∧ ∃ t : ℝ, 0 < t ∧ f (fun k => (β k : ℝ)) = t • b β
  kernel : ∀ y, pullReal M y = 0 → (aM ⊓ aGᗮ : Submodule ℝ E).starProjection (f y) = 0
  restricts : ∀ β ∈ S, integralPull M β ≠ 0 → integralPull M β ∈ T

namespace LeviRootRestriction

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I K : Type} [Fintype K] (D : LeviRootRestriction E I K)

/-- The common rank of an upper basis and a basis of a complementary Levi. -/
def n := Module.finrank ℝ (D.aM ⊓ D.aGᗮ : Submodule ℝ E)

/-- Levi spaces given by intersections of root kernels and having nonzero
Euclidean descent factor. -/
def levis : Finset (Submodule ℝ E) :=
  (D.S.powerset.image (liftLevi D.aR D.b)).filter fun L => descentD D.aG D.aR D.aM L ≠ 0

/-- Roots in the lower Levi, in the original character coordinates. -/
def lower (L : Submodule ℝ E) : Finset (K → ℤ) :=
  D.S.filter (fun β => D.b β ∈ Lᗮ)

/-- Lattices of the lower Levi mapping to a given upper lattice. -/
def above (L : Submodule ℝ E) (J : Submodule ℤ (I → ℤ)) : Finset (Submodule ℤ (K → ℤ)) :=
  (classes (D.lower L) D.n).filter (fun J' => J'.map (integralPull D.M) = J)

end LeviRootRestriction

/-- The root and class injections of II.3.10 and the reindexing on p. 299.
The nonzero condition for lifts in the last assertion is supplied by the
calculation for individual bases. -/
def LeviRootRestrictionStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (I K : Type) [Fintype K] (D : LeviRootRestriction E I K),
    let r := integralPull D.M
    (∀ L ∈ D.levis,
      (∀ β ∈ D.lower L, r β ∈ D.T) ∧ Set.InjOn r (D.lower L) ∧
      (∀ J' ∈ classes (D.lower L) D.n, J'.map r ∈ classes D.T D.n) ∧
      (∀ J, (D.above L J).card ≤ 1) ∧
      (∀ B ∈ rootBases (D.lower L) D.n,
        liftLevi D.aR D.b B = L ∧ B.image r ∈ rootBases D.T D.n)) ∧
    ∀ J : Submodule ℤ (I → ℤ),
      (∀ A ∈ basesIn D.T D.n J, ∀ B ∈ rootLifts D.S r A,
        descentD D.aG D.aR D.aM (liftLevi D.aR D.b B) ≠ 0) →
      ∀ (Y : Type v) [AddCommMonoid Y] (w : Finset (K → ℤ) → Y),
        (∑ A ∈ basesIn D.T D.n J, ∑ B ∈ rootLifts D.S r A, w B) =
          ∑ L ∈ D.levis, ∑ J' ∈ D.above L J, ∑ B ∈ basesIn (D.lower L) D.n J', w B

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.LeviRootRestrictionStatement
