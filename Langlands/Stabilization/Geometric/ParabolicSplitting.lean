import Langlands.Stabilization.Geometric.ParabolicOrbit
import Langlands.Stabilization.Geometric.PlaceSplitting

/-! # Single-place expressions for the parabolic forms -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GMFamily
open scoped Classical RealInnerProductSpace

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- Local values for a fixed argument of the geometric expansion. -/
structure PlaceFactors (ι : Type*) where
  weighted : ι → ℂ
  ordinary : ι → ℂ

variable {ι A : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace PlaceFactors

/-- The ordinary factors always range over the full complement, even when
only a subset of distinguished places is used. -/
def term (D : PlaceFactors ι) (i : ι) : ℂ :=
  D.weighted i * ∏ j ∈ Finset.univ.erase i, D.ordinary j

def contribution (c : A → ℂ) (D : A → PlaceFactors ι) (s : Finset ι) : ℂ :=
  ∑ i ∈ s, ∑ᶠ x, c x * (D x).term i

/-- Separate finiteness at each distinguished place permits exchanging the sums. -/
def Finite (c : A → ℂ) (D : A → PlaceFactors ι) : Prop :=
  ∀ i, (Function.support fun x => c x * (D x).term i).Finite

theorem sum_contribution (c : A → ℂ) (D : A → PlaceFactors ι) (h : Finite c D)
    (s : Finset ι) :
    (∑ᶠ x, c x * ∑ i ∈ s, (D x).term i) = contribution c D s := by
  simp only [Finset.mul_sum]
  exact finsum_sum_comm s (fun x i => c x * (D x).term i) (fun i _ => h i)

theorem contribution_restrict (c : A → ℂ) (D : A → PlaceFactors ι) (s : Finset ι)
    (h : ∀ i ∉ s, ∀ x, (D x).term i = 0) :
    contribution c D Finset.univ = contribution c D s := by
  symm
  exact Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [h i hi])

variable (D : PlaceFactors ι) (o : ι) (R : Finset E) (a : Submodule ℝ E)

/-- The binary laws, proper-Levi comparison and identifications at the full
set and singletons for the invariant and endoscopic weighted values. -/
def DifferenceInput (I J : ℂ) : Prop :=
  ∃ T U : SplittingTable ι a, T.Splits o R ∧ U.Splits o R ∧
    (∀ s : Finset ι, s.Nonempty → ∀ L ∈ leviSpaces R a, L ≠ centralSpace R →
      U.value s L = T.value s L) ∧
    T.value Finset.univ (centralSpace R) = I ∧ U.value Finset.univ (centralSpace R) = J ∧
    D.ordinary = T.ordinary ∧
    D.weighted = fun i => U.value {i} (centralSpace R) - T.value {i} (centralSpace R)

/-- Principal input at an unstable place `u`, or the auxiliary product rule.
The alternative is selected by the global datum. -/
def StableInput (u : ι) (principal : Prop) (S : ℂ) : Prop :=
  (principal ∧ ∃ (T : SplittingTable ι a) (n : Submodule ℝ E → Submodule ℝ E → ℕ),
    T.SplitsStable o R n ∧ n (centralSpace R) a = 1 ∧ n a (centralSpace R) = 1 ∧
    (∀ s : Finset ι, u ∈ s → ∀ L ∈ leviSpaces R a, L ≠ centralSpace R → T.value s L = 0) ∧
    T.value Finset.univ (centralSpace R) = S ∧ D.ordinary = T.ordinary ∧
    D.weighted = fun i => T.value {i} (centralSpace R)) ∨
  (¬principal ∧ ∃ B : Finset ι → ℂ, B Finset.univ = S ∧ D.weighted = (fun i => B {i}) ∧
    ∀ i s, i ∉ s → o ∈ s → B (insert i s) = D.ordinary i * B s + B {i} * ∏ j ∈ s, D.ordinary j)

variable {D o R a}

theorem DifferenceInput.expand {I J : ℂ} (h : D.DifferenceInput o R a I J)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hp : a ≠ centralSpace R) :
    J - I = ∑ i, D.term i := by
  obtain ⟨T, U, hT, hU, hpr, rfl, rfl, hb, hd⟩ := h
  simp only [term, hd, hb]
  exact T.difference U o hR ha hp hT hU hpr _ (Finset.mem_univ _)

theorem StableInput.expand {u : ι} {principal : Prop} {S : ℂ}
    (h : D.StableInput o R a u principal S)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hp : a ≠ centralSpace R) :
    S = ∑ i, D.term i := by
  rcases h with ⟨_, T, n, hT, hl, hr, hpr, rfl, hb, hd⟩ | ⟨_, B, rfl, hd, hs⟩
  · simp only [term, hd, hb]
    exact T.principal o hR ha hp n hT hl hr u hpr _ (Finset.mem_univ _) (Finset.mem_univ _)
  · simp only [term, hd]
    exact auxiliary_placeExpansion o B D.ordinary hs _ (Finset.mem_univ _)

end PlaceFactors

namespace ParabolicTerms

open GeometricRange PlaceFactors

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV) (f : TV.space)
    (o : V) (R : Finset E) (a : P.Levi → Submodule ℝ E)
    (hR : IsRootSet R) (ha : ∀ L, IsLeviSpace R (a L)) (hp : ∀ L, a L ≠ centralSpace R)

/-- The stable coefficient of a basis element on the auxiliary group. -/
def stableCoefficient (L : P.Levi) (e : (P.term L).Endo)
    (δ : ↥((P.term L).endo e).basis.Δ) : ℂ :=
  ((P.term L).endo e).coefficients.stable orbital ((P.term L).endo e).quasiSplit δ

include hR ha hp in
/-- Equation (2.6) from the binary inputs and coefficient comparison. -/
theorem sub_par_split (hf : P.FiniteAt f)
    (hc : ∀ L γ, (P.term L).coefficients.aEnd γ = (P.term L).coefficients.a γ)
    (D : ∀ L, (P.term L).basis.Γ → PlaceFactors V)
    (hs : ∀ L γ, (D L γ).DifferenceInput o R (a L) ((P.term L).weighted γ f)
      ((P.term L).endoscopicWeighted γ f))
    (hd : ∀ L, PlaceFactors.Finite (P.term L).coefficients.a (D L)) :
    P.endoscopicPar f - P.invariantPar f =
      ∑ L, P.weylRatio L * contribution (P.term L).coefficients.a (D L) Finset.univ := by
  rw [P.sub_par_eq_sum f hf hc]
  refine Finset.sum_congr rfl fun L _ => congrArg (P.weylRatio L * ·) ?_
  rw [← sum_contribution _ _ (hd L)]
  exact finsum_congr fun γ => congrArg ((P.term L).coefficients.a γ * ·)
    ((hs L γ).expand hR (ha L) (hp L))

include hR ha hp in
/-- Equation (2.7), with the global endoscopic datum indexing all local factors. -/
theorem stablePar_split (u : V) (principal : ∀ L, (P.term L).Endo → Prop)
    (D : ∀ L (e : (P.term L).Endo), ↥((P.term L).endo e).basis.Δ → PlaceFactors V)
    (hs : ∀ L e δ, (D L e δ).StableInput o R (a L) u (principal L e)
      (((P.term L).endo e).stableWeighted δ f))
    (hd : ∀ L e, PlaceFactors.Finite (P.stableCoefficient L e) (D L e)) :
    P.stablePar f = ∑ L, P.weylRatio L * ∑ e, (((P.term L).endo e).iota : ℂ) *
      contribution (P.stableCoefficient L e) (D L e) Finset.univ := by
  refine Finset.sum_congr rfl fun L _ => congrArg (P.weylRatio L * ·) ?_
  refine Finset.sum_congr rfl fun e _ => congrArg ((((P.term L).endo e).iota : ℂ) * ·) ?_
  rw [← sum_contribution _ _ (hd L e)]
  exact finsum_congr fun δ => congrArg (P.stableCoefficient L e δ * ·)
    ((hs L e δ).expand hR (ha L) (hp L))

end ParabolicTerms
end Langlands.Stabilization.Geometric
