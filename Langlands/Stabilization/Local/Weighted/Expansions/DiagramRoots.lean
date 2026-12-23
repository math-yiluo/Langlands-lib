import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpace
import Langlands.Endoscopy.Weighted.DiagramRootCover
import Langlands.Endoscopy.Weighted.LogGerm.TwistPullback

/-! # Root pullback on split cocharacters of a diagram -/

noncomputable section
open Filter Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.LogGerm
open scoped Classical

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {I K : Type}

/-- The transpose action of the matrix of a split torus homomorphism. -/
def integralPull [Fintype K] (M : K → I → ℤ) : (K → ℤ) →ₗ[ℤ] (I → ℤ) where
  toFun := pullChar M
  map_add' x y := by ext; simp [pullChar, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by ext; simp [pullChar, Finset.mul_sum, mul_left_comm]

/-- Nonzero restrictions of ambient roots in denominator `N` coordinates. -/
def sourceNumerators (C : DiagramAmbient P H G) (y : I → G.Y) (N : ℕ) : Finset (I → ℤ) :=
  (Set.finite_range (fun α : D.I => N • (fun i => diagramRestriction C α (y i)))).toFinset.erase 0

/-- Scaled centralizer roots on the endoscopic side. `N` is taken divisible by
all the row multipliers. -/
def targetNumerators (C : DiagramAmbient P H G) (y' : K → D'.Y) (N : ℕ) : Finset (K → ℤ) :=
  (Set.finite_range (fun a : A.I => (N / P.multiplier a) •
    (fun k => D'.datum.root' (C.firstIndex a) (y' k)))).toFinset.erase 0

/-- II.3.8 (1) for the four rows of a diagram and the resulting maps on
classes and logarithmic germs for isogenous split components. -/
def DiagramRootsStatement : Prop :=
  ∀ {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
    {P : DiagramRootTable T} {C : DiagramAmbient P H G}, DiagramRootCover C →
    (∀ a : A.I, ∃ α : D.I, ∀ z : G.Y,
      D'.datum.root' (C.firstIndex a) (T.π (C.g z)) = P.multiplier a • diagramRestriction C α z) ∧
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] (I K : Type) [Fintype I] [Fintype K]
      (y : I → G.Y) (y' : K → D'.Y) (M : K → I → ℤ) (L : I → K → ℤ) (d N : ℕ),
      0 < d → 0 < N → (∀ a, P.multiplier a ∣ N) →
      (∀ i, T.π (C.g (y i)) = ∑ k, M k i • y' k) →
      (∀ i, pullChar M (L i) = Pi.single i (d : ℤ)) →
      (∀ k, pullChar L (M k) = Pi.single k (d : ℤ)) →
      let S := sourceNumerators C y N
      let S' := targetNumerators C y' N
      let b := integralPull M
      Function.Injective b ∧ (∀ m ∈ S', b m ∈ S) ∧
      Function.Injective (fun J : Submodule ℤ (K → ℤ) => J.map b) ∧
      ∃ e : Germ (atOne F K) ℂ ≃ₗ[ℂ] Germ (atOne F I) ℂ,
        (∀ f, e (germ F K f) = germ F I (f ∘ torusMap M)) ∧
        ∀ (n : ℕ) (J : Submodule ℤ (K → ℤ)),
          (J ∈ classes S' n → J.map b ∈ classes S n) ∧
          (rationalU F N S' n J).map e.toLinearMap ≤ rationalU F N S n (J.map b)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.DiagramRootsStatement
