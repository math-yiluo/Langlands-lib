import Langlands.GroupScheme.KottwitzRankSignHilbertStatement

/-! # A local comparison using one diagonal for each Killing form -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical

universe u
namespace Langlands.GroupScheme

/-- The quadratic Hilbert sign, defined by representation by the binary norm form. -/
def KottwitzHilbert.normSign {K : Type*} [Field K] (a b : Kˣ) : ℤˣ :=
  if ∃ x y : K, x ^ 2 - (a : K) * y ^ 2 = (b : K) then 1 else -1

open KottwitzHilbert

/-- There are local Killing diagonals with equal determinant classes after discarding
radical lines, whose Hasse signs have product the rank sign. -/
def KottwitzRankSignLocalStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] (_ : IsConnectedReductive G)
    (q : QuasiSplitInnerForm G) [IsAffineHom q.model.X.hom],
    ∃ (m n : ℕ) (a : Fin m → K) (b : Fin n → K),
      IsKillingDiagonal q.model a ∧ IsKillingDiagonal G b ∧
      (∃ u : Kˣ, (∏ i, coefficient (a i)) = (∏ j, coefficient (b j)) * u ^ 2) ∧
      kottwitzRankSign q = hasse normSign a * hasse normSign b

end Langlands.GroupScheme
