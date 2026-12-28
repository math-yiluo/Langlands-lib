import Langlands.Endoscopy.Weighted.CentralizerPointFibres
import Langlands.Endoscopy.Weighted.HitTrace

/-! # From lifted lattice hits to the twisted rational action count -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory GroupoidCardinality GMFamily
open scoped Classical
universe u v w z t s₀
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace CentralizerQuotient.OrbitTable
variable {T X : Type z} [CommGroup T] {C : CentralizerQuotient T} {I : Type t}
  [MulAction T X] (P : C.OrbitTable I X)

/-- All compact cosets for the orbits, counted once before kernel multiplicity. -/
abbrev CompactPoints := Σ i, C.compact ⧸ (P.level i).subgroupOf C.compact

instance (i : I) : Finite (C.compact ⧸ (P.level i).subgroupOf C.compact) :=
  Nat.finite_of_card_ne_zero (P.index i)

theorem card_eq [Finite I] : P.fibres.card = C.factor * Nat.card P.CompactPoints := by
  let := Fintype.ofFinite I
  rw [PointFibres.card_eq_sum, Nat.card_sigma, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => P.mass i

end CentralizerQuotient.OrbitTable

namespace HeightBlock.ChamberCells.ClassLabels
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{u,v,w} a} {A : B.ChamberCells R}
  {S : Type s₀} [AddCommGroup S] {χ : AddChar S ℂ} {d : ℝ} (D : A.ClassLabels χ d)
  (L : Submodule ℝ E) (Q : Finset E) (Γ : AddSubgroup ↥(a ⊓ Lᗮ)) [DiscreteTopology Γ]
  (b : ℂ) (q r : ℕ) (ξ : ↥(a ⊓ Lᗮ))

/-- Hits with a choice of compact coset label at every place. -/
abbrev LabelledHits (l : S) := Σ p : A.Index L Q Γ D.inv ξ l, D.labels.X p.1.val p.2.1

theorem hitMass_card (l : S) : D.hitMass L Q Γ b q r ξ l =
    b * (q : ℂ) ^ r * d * Nat.card (D.LabelledHits L Q Γ ξ l) := by
  rw [hitMass, Nat.card_sigma, Nat.cast_sum, Finset.mul_sum]

variable {T : Type z} [CommGroup T] (C : CentralizerQuotient T)

/-- A twisted rational action with a uniform projection from the full labelled hits
to the compact cosets for the face. The projection can mix different cells. -/
structure LiftedOrbits (n : ℕ) (l : S) where
  X : Type z
  [action : MulAction T X]
  I : Type t
  [finite : Finite I]
  table : C.OrbitTable I X
  project : D.LabelledHits L Q Γ ξ l → table.CompactPoints
  lifts : ∀ y, Nat.card {x // project x = y} = q ^ n

namespace LiftedOrbits
attribute [instance] action finite
variable {D L Q Γ ξ C q} {n : ℕ} {l : S} (W : D.LiftedOrbits.{u,v,w,z,t,s₀} L Q Γ q ξ C n l)

theorem card_hits : Nat.card (D.LabelledHits L Q Γ ξ l) = Nat.card W.table.CompactPoints * q ^ n := by
  let := Fintype.ofFinite W.table.CompactPoints
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv W.project), Nat.card_sigma]
  simp only [W.lifts, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

theorem count (hd : (q : ℝ) ^ (r + n) * d = 1) :
    W.table.fibres.card = D.hitMass L Q Γ C.factor q r ξ l := by
  have hh := congrArg (Complex.ofReal) hd
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_one, pow_add] at hh
  rw [W.table.card_eq, D.hitMass_card, W.card_hits, Nat.cast_mul, Nat.cast_pow]
  calc
    _ = C.factor * ↑(Nat.card W.table.CompactPoints) * ((q : ℂ) ^ r * (q : ℂ) ^ n * d) := by rw [hh, mul_one]
    _ = _ := by ring

end LiftedOrbits

variable [Fintype S]

/-- Fourier coefficients of the twisted action groupoid counts coincide with the
finite chamber coefficients after the density and lift powers cancel. -/
theorem trace_of_lifted_orbits (n : ℕ) (hd : (q : ℝ) ^ (r + n) * d = 1)
    (W : ∀ l, D.LiftedOrbits.{u,v,w,z,t,s₀} L Q Γ q ξ C n l)
    (f : AddChar S ℂ → ℂ)
    (h : ∀ l, ∑ ψ : AddChar S ℂ, ψ l * f ψ = (W l).table.fibres.card) (ψ : AddChar S ℂ) :
    f ψ = D.hitTrace L Q Γ C.factor q r ξ ψ := by
  have hs : ClassSpectrum (fun l : S => -l) (D.hitMass L Q Γ C.factor q r ξ) ψ (f ψ) := by
    refine ⟨f, rfl, fun l => ?_⟩
    rw [h, (W l).count r hd]
    simp only [neg_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hitTrace, eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), mul_comm]
  exact hs.inversion

end HeightBlock.ChamberCells.ClassLabels
end Langlands.Endoscopy.Weighted
