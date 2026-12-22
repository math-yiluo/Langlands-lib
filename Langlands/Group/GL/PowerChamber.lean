import Langlands.Group.GL.OppositeBlocks

/-! # Ordered blocks separated by the growth of matrix powers -/

open Filter Topology
namespace Langlands.GeneralLinear.BlockShape
universe u

variable {K : Type u} [Field K] [TopologicalSpace K] {n : ℕ} (B : BlockShape n)

/-- A scalar in the band for block `i` passes the forward tests against
all later blocks and the inverse tests against all earlier ones. -/
def PowerBand (a : Fin B.length → Fin B.length → Kˣ) (i : Fin B.length) (v : Kˣ) : Prop :=
  (∀ j, i < j → Tendsto (fun k : ℕ => ((a i j * v : Kˣ) : K) ^ k) atTop (𝓝 0)) ∧
  ∀ j, j < i → Tendsto (fun k : ℕ => (((a j i)⁻¹ * v⁻¹ : Kˣ) : K) ^ k) atTop (𝓝 0)

/-- Every row in a specified block tends to zero under scaled powers. -/
def Decays (x : GeneralLinear n K) (i : Fin B.length) (b : Kˣ) : Prop :=
  ∀ p, B.coordinateBlock p = i → ∀ q,
    Tendsto (fun k : ℕ => (b : K) ^ k * (x ^ k) p q) atTop (𝓝 0)

/-- For each pair of blocks in increasing order, one scale contracts
the first block and its reciprocal contracts the inverse of the second. -/
def PowerChamber (a : Fin B.length → Fin B.length → Kˣ) (x : GeneralLinear n K) : Prop :=
  x ∈ B.leviSubgroup K ∧ ∀ i j, i < j →
    B.Decays x i (a i j) ∧ B.Decays x⁻¹ j (a i j)⁻¹

/-- Stability, separation of transporters, contraction of the upper radical
and detection of block assignments on the diagonal torus. -/
def PowerChamberStatement : Prop :=
  ∀ {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {n : ℕ} (B : BlockShape n) (a : Fin B.length → Fin B.length → Kˣ),
    (∀ x, B.PowerChamber a x →
      (∀ g ∈ B.leviSubgroup K, B.PowerChamber a (g⁻¹ * x * g)) ∧
      (∀ y, B.PowerChamber a y → ∀ g, x * g = g * y → g ∈ B.leviSubgroup K) ∧
      (∀ v ∈ B.unipotentSubgroup K,
        Tendsto (fun k : ℕ => x ^ k * v * (x ^ k)⁻¹) atTop (𝓝 1))) ∧
    ∀ (d : Fin n → Kˣ) (D : GeneralLinear n K),
      D.val = Matrix.diagonal (fun p => (d p : K)) →
      (B.PowerChamber a D ↔ ∀ p, B.PowerBand a (B.coordinateBlock p) (d p)) ∧
      ∀ x, B.PowerChamber a x → ∀ g : GeneralLinear n K, x * g = g * D →
        (∀ p q, g p q ≠ 0 → B.PowerBand a (B.coordinateBlock p) (d q)) ∧
        ∃ σ : Equiv.Perm (Fin n), ∀ p, B.PowerBand a (B.coordinateBlock p) (d (σ p))

end Langlands.GeneralLinear.BlockShape
