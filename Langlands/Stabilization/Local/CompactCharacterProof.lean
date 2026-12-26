import Langlands.Stabilization.Local.CompactCharacter
import Langlands.Stabilization.Local.ChamberDescentProof
import Langlands.Stabilization.Local.ChamberTranslationProof

/-! # Linearity, polynomiality and invariance of the compact weighted character

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.3, formula (1) and the proof of the Proposition, pp. 939–941. The
chamber inversion theorem gives finiteness of the lattice sum and independence
of the deep shifts; the imaginary translation law multiplies each summand by a
phase; integrability on the contour gives additivity in the test. -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.Chamber.InducingFamily
open GMFamily Spectral

universe u v
variable {V : Type v} [AddCommGroup V] [Module ℂ V] (D : InducingFamily.{u,v} V)

/-- Finitely many lattice points carry a nonzero twisted summand for any deep
shifts, and the compact value can be computed with those shifts. -/
private theorem move (f : V) (μ : D.Parameter) (ν : parabolics D.R D.a → D.a →ₗ[ℝ] ℝ)
    (hν : ∀ P, DeepShift (D.w P) (ν P) D.poles) :
    {x : D.Λ | ∃ P, summand D.σ D.ω ν (twist μ (D.J f)) x P ≠ 0}.Finite ∧
    D.compactJ f μ = chamberSum D.σ D.ω ν (twist μ (D.J f)) := by
  have h := ((chamberInversion D.a D.neg).2 D.poles D.rays).2 D.σ D.ω D.w D.ν ν
    (D.J f) 0 D.full D.partition D.dir D.deep hν (D.rational f)
  constructor
  · apply h.1.subset
    rintro x ⟨P,hP⟩
    refine ⟨P, fun hz => hP ?_⟩
    rw [summand_twist, ← h.2.1, hz, mul_zero]
  · simp only [compactJ, chamberSum, summand_twist, h.2.1]

/-- The lattice function summed in `compactJ` has finite support. -/
private theorem support (f : V) (μ : D.Parameter) :
    Function.HasFiniteSupport (fun x => ∑ P, summand D.σ D.ω D.ν (twist μ (D.J f)) x P) := by
  apply (move D f μ D.ν D.deep).1.subset
  intro x hx
  by_contra hn
  exact hx (Finset.sum_eq_zero fun P _ => by_contra fun hp => hn ⟨P, hp⟩)

/-- Additivity of the compact value in the test. -/
private theorem additive (f g : V) (μ : D.Parameter) :
    D.compactJ (f + g) μ = D.compactJ f μ + D.compactJ g μ := by
  unfold compactJ chamberSum
  rw [← finsum_add_distrib (support D f μ) (support D g μ)]
  apply congrArg finsum
  funext x
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  have add : (fun t => coefficient (D.J (f + g)) x (contour (D.ν P) t)) =
      fun t => coefficient (D.J f) x (contour (D.ν P) t) +
        coefficient (D.J g) x (contour (D.ν P) t) := by
    funext t
    simp only [coefficient, stripped, map_add, Pi.add_apply, add_div]
  simp only [summand_twist]
  unfold summand
  rw [add, integral_add ((D.rational f).integrable D.full D.σ (D.deep P) x)
      ((D.rational g).integrable D.full D.σ (D.deep P) x), mul_add, mul_add]

/-- Complex homogeneity of the compact value in the test. -/
private theorem homogeneous (c : ℂ) (f : V) (μ : D.Parameter) :
    D.compactJ (c • f) μ = c * D.compactJ f μ := by
  unfold compactJ chamberSum
  rw [mul_finsum]
  apply congrArg finsum
  funext x
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [summand_twist]
  simp only [summand, coefficient, stripped, map_smul, Pi.smul_apply,
    smul_eq_mul, mul_div_assoc, integral_const_mul]
  ring

/-- Vanishing of the weighted character off the polar divisor kills every
contour integral, hence the compact value at every twist. -/
private theorem vanish (f : V)
    (h : ∀ z, denominator D.poles z ≠ 0 → D.J f (z, 1) = 0) :
    D.compactJ f = 0 := by
  funext μ
  have hz (x : D.Λ) (P : parabolics D.R D.a) : summand D.σ D.ω D.ν (D.J f) x P = 0 := by
    have h' (t) := h _ ((D.deep P).nonzero t)
    simp [summand, coefficient, stripped, h']
  simp [compactJ, chamberSum, summand_twist, hz]

/-- Two presentations related by `Relabels` give the same compact value:
reindex the lattice and chamber sums and transport each contour integral. -/
theorem Relabels.equal {D D' : InducingFamily.{u,v} V} {μ : D.Parameter} {μ' : D'.Parameter}
    (h : D.Relabels D' μ μ') (f : V) : D.compactJ f μ = D'.compactJ f μ' := by
  obtain ⟨e,q,j,hj,hω,hf⟩ := h
  unfold compactJ chamberSum
  refine finsum_eq_of_bijective e e.bijective fun x => ?_
  refine Fintype.sum_equiv q _ _ fun P => ?_
  unfold summand
  rw [hω, ← hj.integral_comp']
  simp only [hf]

/-- Proof of `CompactCharacterStatement`. -/
theorem compactCharacter : CompactCharacterStatement.{u,v} := by
  intro V _ _ D
  refine ⟨⟨{ toFun := D.compactJ,
              map_add' := fun f g => funext (additive D f g),
              map_smul' := fun c f => funext (homogeneous D c f) }, fun f => rfl⟩,
    ?_, move D, vanish D, fun _ _ _ h => h.equal⟩
  intro f
  obtain ⟨S, h⟩ := (chamberTranslation D.σ D.ω D.ν (D.J f)).2.2 D.poles D.w 0
    D.neg D.rays D.full D.partition D.dir D.deep (D.rational f)
  exact ⟨S, fun x => ∑ P, summand D.σ D.ω D.ν (D.J f) x P, fun μ => (h μ).2⟩

end Langlands.Stabilization.Local.Chamber.InducingFamily
