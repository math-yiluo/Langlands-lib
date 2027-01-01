import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergGLLine
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergUWeight
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergCentral

/-! # The compact coordinate action of a real unitary Levi parameter -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.Weil.Archimedean
open Langlands.Endoscopy.Real.TemperedParameter
open ClassicalTits ClassicalForm ClassicalAdjoint ComplexClassical
open ArchimedeanClassical (component)
open scoped _root_.Matrix Classical ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe w

variable {N : ℕ} {σ : HilbertRepresentation.{0,w} (QuasiSplitUnitary.groupOf Complex.conjAe N)}
  {ψ : UnitaryParameter N} {z : ℂˣ} {g : QuasiSplitUnitary.groupOf Complex.conjAe N}

/-- Compact central direction whose exponential is the scalar matrix at `exp (i θ)²`. -/
def unitaryCentralAxis (N : ℕ) (θ : ℝ) : (unitaryReal N).lieAlgebra := by
  refine ⟨Matrix.diagonal (fun _ => 2 * (θ : ℂ) * Complex.I), ((unitaryLie N).mem _).mpr ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    change conj (2 * (θ : ℂ) * Complex.I) * _ + _ * _ = 0
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  · rw [Matrix.diagonal_apply_ne _ (fun h => hij ((unitaryLie N).p.injective h.symm)),
        Matrix.diagonal_apply_ne _ hij, map_zero, zero_mul, mul_zero, add_zero]

private theorem axis_compact (θ : ℝ) : unitaryCentralAxis N θ ∈ (unitaryReal N).realKAlgebra := by
  rw [(unitaryReal N).mem_realKAlgebra, (unitaryLie N).dagger]
  change (Matrix.diagonal (fun _ : Fin N => 2 * (θ : ℂ) * Complex.I))ᴴ =
    -Matrix.diagonal (fun _ => 2 * (θ : ℂ) * Complex.I)
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, h, Ne.symm h]

private theorem axis_comm (θ : ℝ) (a : Matrix (Fin N) (Fin N) ℂ) :
    Commute (unitaryCentralAxis N θ).val a := by
  change Matrix.diagonal (fun _ => 2 * (θ : ℂ) * Complex.I) * a =
    a * Matrix.diagonal (fun _ => 2 * (θ : ℂ) * Complex.I)
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

private theorem axis_exp (θ : ℝ) (he : Complex.exp (θ * Complex.I) = (z : ℂ))
    (hg : g.val.val = Matrix.diagonal (fun _ => (z : ℂ) ^ 2)) :
    (unitaryReal N).exp (unitaryCentralAxis N θ) = g := by
  apply (unitaryReal N).toUnits_injective
  apply Units.ext
  rw [(unitaryReal N).coe_toUnits_exp]
  change NormedSpace.exp (Matrix.diagonal (fun _ : Fin N => 2 * (θ : ℂ) * Complex.I)) = g.val.val
  rw [hg, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, mul_assoc, two_mul, Complex.exp_add, he, sq]

set_option maxHeartbeats 800000 in
private theorem compact_scalar {P : ParabolicPair (unitaryReal N)}
    {δ : HilbertRepresentation.{0,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    {D : UData N} (hp : IsPresentation σ P δ ν) (hm : D.Matches P δ ν)
    (hz : ‖(z : ℂ)‖ = 1) (hg : g.val.val = Matrix.diagonal (fun _ => (z : ℂ) ^ 2))
    (v : σ.Space) : σ.action g v = (z : ℂ) ^ unitaryCentralWeight D • v := by
  obtain ⟨C,b,β,e,t,hb,_,hlam⟩ := hm
  let θ := Complex.arg (z : ℂ)
  have he : Complex.exp (θ * Complex.I) = (z : ℂ) := by
    simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  let Y := centralCartanLift C (unitaryCentralAxis N θ) (axis_compact θ) (axis_comm θ)
  have hw (k : UnitaryBlocks.Index D.blocks D.residualRank) :
      UnitaryBlocks.compactWeight e t k Y = 2 * (θ : ℂ) * Complex.I := by
    apply smul_left_injective ℂ (b.ne_zero k)
    refine ((hb k).1 Y).symm.trans ?_
    change Matrix.diagonal (fun _ => 2 * (θ : ℂ) * Complex.I) *ᵥ b k = _
    exact funext fun i => Matrix.mulVec_diagonal _ _ _
  have hv : C.lam Y = (unitaryCentralWeight D : ℂ) * (θ * Complex.I) := by
    rw [hlam, unitaryCentralWeight, Int.cast_add, add_mul, Int.cast_sum, Int.cast_sum,
      Finset.sum_mul, Finset.sum_mul]
    conv => rhs; rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : Complex.I * e j Y = 2 * (θ : ℂ) * Complex.I := hw (.inl (j,false))
      push_cast
      linear_combination ((D.block j).1 : ℂ) * hj
    · refine Finset.sum_congr rfl fun l _ => ?_
      have hl : Complex.I * t l Y = 2 * (θ : ℂ) * Complex.I := hw (.inr l)
      linear_combination (D.weight l : ℂ) / 2 * hl
  rw [← axis_exp θ he hg, presentation_central hp C _ (axis_compact θ) (axis_comm θ), hv,
    Complex.exp_int_mul, he]

/-- In positive dimension the action at the square of a unit scalar is the determinant
of the parameter evaluated at the scalar itself. -/
theorem unitary_compact_scalar (hN : 0 < N) (hp : IsUnitaryParameter N σ ψ)
    (hz : ‖(z : ℂ)‖ = 1) (hg : g.val.val = Matrix.diagonal (fun _ => (z : ℂ) ^ 2))
    (v : σ.Space) : σ.action g v = (ψ.param.hom (RealWeil.ofComplex z)).left.val.det • v := by
  obtain ⟨P,δ,ν,hπ,D,hm,he⟩ := hp
  rw [unitary_angular_det hN he hz]
  exact compact_scalar hπ hm hz hg v

/-- The test on the middle factor of width at most one. -/
theorem unitaryLineAction (hp : IsUnitaryParameter N σ ψ) (hs : Subsingleton (Fin N)) :
    UnitaryLineAction σ ψ := by
  intro x z hz g hg v
  rw [unitary_compact_scalar (Nat.zero_lt_of_lt x.isLt) hp hz hg]
  congr 1
  generalize (ψ.param.hom (RealWeil.ofComplex z)).left.val = A
  have ha : A = Matrix.diagonal (fun i => A i i) := by
    ext i j
    rw [hs.elim i j, Matrix.diagonal_apply_eq]
  conv => lhs; rw [ha, Matrix.det_diagonal, Fintype.prod_eq_single x (fun y h => (h (hs.elim y x)).elim)]

open SplitBC

/-- The Hilbert presentation and the parameter determine the action on every compact
coordinate of a standard unitary flag with injective level. -/
theorem coordinateAction_of_unitary {b : Family} {n : ℕ} {c : EvenOrthogonal.Cuts n}
    {π : HilbertRepresentation.{0,w} (unitaryStandard b c).pair.leviSubgroup}
    {Φ : ClassicalAdjoint.Parameter (ClassicalTits.Unitary.level b c) .unitary component}
    {F : ClassicalTits.Frame .linear (size b n) ℂ (QuasiSplitUnitary.groupOf Complex.conjAe (size b n))}
    (hl : Function.Injective (ClassicalTits.Unitary.level b c).level)
    (hf : ∀ m, F.read m = m.val.val) (hp : RealLevi.IsUnitaryLeviParameter b c π Φ) :
    CoordinateAction F (Component.onZero π) Φ := by
  obtain ⟨τ,σ,χ,ψ,hm,hτ,_,hψ,rfl⟩ := hp
  exact coordinateAction_of_lines hl hf hm
    (fun k => glLineAction (hτ k).1.2.1 (hτ k).2) (unitaryLineAction hψ)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
