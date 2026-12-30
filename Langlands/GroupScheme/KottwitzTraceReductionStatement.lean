import Langlands.GroupScheme.KottwitzRankSignNormReductionStatement
import Langlands.Algebra.CentralSimpleReducedTrace

/-! # A sufficient decomposition into division and split trace forms -/

noncomputable section
open AlgebraicGeometry
universe u
namespace Langlands.GroupScheme
namespace KottwitzHilbert

/-- Comparison of two functions by isometry, changes of coordinates, orthogonal
sums, scalar restriction with transfer, and split versus division trace-zero
pairs. The index counts the sum of the reduced degrees minus one per pair. -/
inductive TraceDecomposition : {K : Type u} → [Field K] →
    {V W : Type u} → [AddCommGroup V] → [Module K V] → [AddCommGroup W] → [Module K W] →
    ℕ → (V → K) → (W → K) → Prop
  | same {K V : Type u} [Field K] [AddCommGroup V] [Module K V] (f : V → K) :
      TraceDecomposition 0 f f
  | change {K V W X Y : Type u} [Field K] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
      {r : ℕ} {f : V → K} {g : W → K} (h : TraceDecomposition r f g)
      (a : X ≃ₗ[K] V) (b : Y ≃ₗ[K] W) : TraceDecomposition r (f ∘ a) (g ∘ b)
  | sum {K V W X Y : Type u} [Field K] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
      {r s : ℕ} {f : V → K} {g : W → K} {p : X → K} {q : Y → K}
      (h : TraceDecomposition r f g) (h' : TraceDecomposition s p q) :
      TraceDecomposition (r+s) (fun z : V × X => f z.1 + p z.2) (fun z : W × Y => g z.1 + q z.2)
  | transfer {K L V W : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
      [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V]
      [AddCommGroup W] [Module L W] [Module K W] [IsScalarTower K L W]
      {r : ℕ} {f : V → L} {g : W → L} (h : TraceDecomposition r f g)
      (l : L →ₗ[K] K) (hl : Function.Surjective l) : TraceDecomposition r (l ∘ f) (l ∘ g)
  | division (K D V : Type u) [Field K] [DivisionRing D] [Algebra K D]
      [FiniteDimensional K D] [Algebra.IsCentral K D] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (hd : Module.finrank K V = CentralSimple.reducedDegree K D) :
      TraceDecomposition (CentralSimple.reducedDegree K D - 1)
        (fun x : LinearMap.ker (LinearMap.trace K V) => LinearMap.trace K V (x.val ^ 2))
        (fun x : LinearMap.ker (CentralSimple.reducedTraceLinear K D) =>
          CentralSimple.reducedTraceLinear K D (x.val ^ 2))

end KottwitzHilbert
open KottwitzHilbert

/-- The filled negative Killing forms have a trace decomposition accounting for
the parity of the split-rank difference. -/
def KottwitzTraceCondition : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] (_ : IsConnectedReductive G) (_ : ¬ IsQuasiSplit G)
    (q : QuasiSplitInnerForm G) [IsAffineHom q.model.X.hom],
    ∃ (n r : ℕ) (a b : Fin n → K), IsKillingDiagonal q.model a ∧ IsKillingDiagonal G b ∧
      (∃ z : ℤ, ((splitRank q.model).toNat : ℤ) - (splitRank G).toNat = r + 2 * z) ∧
      TraceDecomposition r (filled a) (filled b)

/-- A trace decomposition suffices for the comparison by transferred binary norms. -/
def KottwitzTraceReductionStatement : Prop :=
  KottwitzTraceCondition.{u} → KottwitzRankSignNormCondition.{u}

end Langlands.GroupScheme
