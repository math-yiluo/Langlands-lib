import Langlands.Automorphic.CuspidalBandIrreducibilityStatement
import Langlands.Automorphic.CuspidalUnitaryForm
import Langlands.Automorphic.CuspidalJointAdmissibility
import Langlands.Automorphic.OperatorUnitaryFormComparison
import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.Unitary.IrreducibleIntertwining

/-! # Irreducibility of the determinant-band completion -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 300000

open NumberField IsDedekindDomain Langlands.Global ArchimedeanGL
open scoped ComplexInnerProductSpace

namespace Langlands.Automorphic

open HilbertCoefficientComparison

section Projection

variable {F V H : Type} [Field F] [NumberField F] {n : ℕ}
  [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : AdelicGL F n →* (H →L[ℂ] H)) (j : V →ₗ[ℂ] H)
  (d : EnvelopingAlgebra F n → V → V)
  (hC : JointFiniteCoefficientLifts π (AdelicGL.ofInfinite F n) j d)

private abbrev curve (X : RealLieAlgebra F n) (t : ℝ) :=
  AdelicGL.ofInfinite F n (infiniteOneParameter F n X t)

private abbrev realD (X : RealLieAlgebra F n) :=
  d (envelopingGenerator F n (complexify F n X))

private theorem curve_neg (X : RealLieAlgebra F n) (t : ℝ) :
    curve X (-t) = (curve X t)⁻¹ := by
  unfold curve infiniteOneParameter
  rw [← map_inv, ← map_inv]
  congr 2
  apply Units.ext
  change NormedSpace.exp ((-t) • realLieAlgebraToMatrix F n X) =
    NormedSpace.exp (-(t • realLieAlgebraToMatrix F n X))
  rw [neg_smul]

include hC in
private theorem hasDerivAt_coefficient (w : H) (X : RealLieAlgebra F n) (v : V) :
    HasDerivAt (fun t => ⟪w, π (curve X t) (j v)⟫) ⟪w, j (realD d X v)⟫ 0 := by
  obtain ⟨C, hval, hD, -⟩ := hC w
  have h := hasDerivAt_smooth_oneParameter F n (C v) X 1 0
  simp only [one_mul, infiniteOneParameter_zero] at h
  have hL : smoothDifferential F n X (C v) = C (realD d X v) := by
    rw [hD, envelopingAction_real_generator]
  rw [hL, hval, map_one, map_one, one_apply_eq_self] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hval v _).symm)

variable (hn : ∀ g x, ‖π g x‖ = ‖x‖)

include hC hn in
private theorem commutingForm_skew (B : H →L[ℂ] H)
    (hB : ∀ g x, B (π g x) = π g (B x))
    (hSymm : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (X : RealLieAlgebra F n) (x y : V) :
    ⟪B (j (realD d X x)), j y⟫ + ⟪B (j x), j (realD d X y)⟫ = 0 := by
  have heq : (fun t : ℝ => star ⟪B (j y), π (curve X (-t)) (j x)⟫) =
      fun t => ⟪B (j x), π (curve X t) (j y)⟫ := by
    funext t
    calc
      _ = ⟪π (curve X (-t)) (j x), B (j y)⟫ :=
        inner_conj_symm (𝕜 := ℂ) _ _
      _ = ⟪B (π (curve X (-t)) (j x)), j y⟫ := (hSymm _ _).symm
      _ = ⟪π (curve X (-t)) (B (j x)), j y⟫ := congrArg (fun z : H => ⟪z, j y⟫) (hB _ _)
      _ = _ := by
        rw [curve_neg]
        have h := Langlands.Analysis.inner_map_eq_inner_inv
          (Langlands.Archimedean.linearRepresentation π) hn (curve X t)⁻¹ (B (j x)) (j y)
        change ⟪π (curve X t)⁻¹ (B (j x)), j y⟫ =
          ⟪B (j x), π ((curve X t)⁻¹)⁻¹ (j y)⟫ at h
        rwa [inv_inv] at h
  have hy := hasDerivAt_coefficient π j d hC (B (j x)) X y
  have hx := hasDerivAt_coefficient π j d hC (B (j y)) X x
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have h := (hx.scomp_of_eq (0 : ℝ) hneg neg_zero.symm).star
  have hstar : star ⟪B (j y), j (realD d X x)⟫ = ⟪B (j (realD d X x)), j y⟫ :=
    (inner_conj_symm (𝕜 := ℂ) _ _).trans (hSymm _ _).symm
  have h' : HasDerivAt (fun t => ⟪B (j x), π (curve X t) (j y)⟫)
      (-⟪B (j (realD d X x)), j y⟫) 0 := by
    simpa only [Function.comp_def, neg_smul, one_smul, star_neg, hstar, heq] using h
  rw [hy.unique h', add_neg_cancel]

variable {ρ : Representation ℂ (FiniteAdelicGL F n) V}
  {κ : Representation ℂ (standardInfiniteCompact F n) V}
  (hF : ∀ g v, π (AdelicGL.ofFinite F n g) (j v) = j (ρ g v))
  (hK : ∀ (k : standardInfiniteCompact F n) v,
      π (AdelicGL.ofInfinite F n k.val) (j v) = j (κ k v))
  (hj : Function.Injective j)

include hC hn hF hK hj in
private def commutingForm (B : H →L[ℂ] H)
    (hB : ∀ g x, B (π g x) = π g (B x))
    (hSymm : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hPos : ∀ x, (⟪x, x⟫ : ℂ).re ≤ (⟪B x, x⟫ : ℂ).re)
    (D : RealLieAlgebra F n → Module.End ℂ V)
    (hD : ∀ X v, D X v = realD d X v) : OperatorUnitaryFormCore ρ κ D := by
  have hInv (g : AdelicGL F n) (x y : H) :
      ⟪B (π g x), π g y⟫ = ⟪B x, y⟫ := by
    rw [hB]
    let i : H →ₗᵢ[ℂ] H := ⟨(π g).toLinearMap, hn g⟩
    exact i.inner_map_map _ _
  exact
    { finiteForm :=
        { inner x y := ⟪B (j x), j y⟫
          conj_inner_symm x y := (inner_conj_symm (𝕜 := ℂ) _ _).trans (hSymm _ _).symm
          re_inner_nonneg x := (inner_self_nonneg (𝕜 := ℂ)).trans (hPos (j x))
          add_left x y z := by simp only [map_add, inner_add_left]
          smul_left x y s := by simp only [map_smul, inner_smul_left]
          definite x hx := by
            have h := (hPos (j x)).trans_eq (congrArg Complex.re hx)
            exact hj (((re_inner_self_nonpos (𝕜 := ℂ)).mp h).trans (map_zero j).symm)
          invariant g x y := by
            rw [← hF g x, ← hF g y]
            exact hInv _ _ _ }
      compact_invariant k x y :=
        (congrArg₂ (fun v w : H => ⟪B v, w⟫) (hK k x).symm (hK k y).symm).trans
          (hInv _ _ _)
      real_skew X x y := by
        rw [hD, hD]
        exact commutingForm_skew π j d hC hn B hB hSymm X x y }

include hC hn hF hK hj in
/-- If the dense source has a unique positive form up to scale, its Hilbert
completion is irreducible. The weak derivatives of its actual coefficients suffice. -/
theorem isIrreducibleSubrepresentation_top_of_unique_form [CompleteSpace H] [Nontrivial H]
    (hDense : DenseRange j)
    (D : RealLieAlgebra F n → Module.End ℂ V)
    (hD : ∀ X v, D X v = realD d X v)
    (b : OperatorUnitaryFormCore ρ κ D)
    (hb : ∀ x y, ⟪j x, j y⟫ = b.finiteForm.inner x y)
    (hscale : ∀ c : OperatorUnitaryFormCore ρ κ D, ∃ a : ℝ, 0 < a ∧ ∀ x y,
      c.finiteForm.inner x y = (a : ℂ) * b.finiteForm.inner x y) :
    Langlands.Analysis.IsIrreducibleSubrepresentation
      (Langlands.Archimedean.linearRepresentation π) (⊤ : Submodule ℂ H) := by
  refine ⟨by simp, top_ne_bot, fun _ _ _ => Submodule.mem_top, ?_⟩
  intro W _ hW hInv
  let : CompleteSpace W := hW.completeSpace_coe
  let P := W.starProjection
  let B : H →L[ℂ] H := 1 + P
  have hP (g : AdelicGL F n) (x : H) : P (π g x) = π g (P x) :=
    Langlands.Analysis.starProjection_map_of_invariant
      (Langlands.Archimedean.linearRepresentation π) hn W hInv g x
  have hB (g : AdelicGL F n) (x : H) : B (π g x) = π g (B x) := by
    simp only [B, add_apply, one_apply_eq_self, map_add, hP]
  have hSymm (x y : H) : ⟪B x, y⟫ = ⟪x, B y⟫ := by
    simp only [B, add_apply, one_apply_eq_self, inner_add_left, inner_add_right]
    exact congrArg (⟪x, y⟫ + ·) (W.inner_starProjection_left_eq_right x y)
  have hPos (x : H) : (⟪x, x⟫ : ℂ).re ≤ (⟪B x, x⟫ : ℂ).re := by
    simp only [B, add_apply, one_apply_eq_self, inner_add_left, Complex.add_re]
    exact le_add_of_nonneg_right ((sq_nonneg _).trans_eq (W.re_inner_starProjection_eq_normSq x).symm)
  let c := commutingForm π j d hC hn hF hK hj B hB hSymm hPos D hD
  obtain ⟨a, -, ha⟩ := hscale c
  have hA (x y : V) : ⟪B (j x), j y⟫ = ⟪(a : ℂ) • j x, j y⟫ := by
    calc
      _ = (a : ℂ) * b.finiteForm.inner x y := ha x y
      _ = _ := by rw [← hb, inner_smul_left, Complex.conj_ofReal]
  have hEq (x : H) : B x = (a : ℂ) • x := by
    refine hDense.induction_on x (isClosed_eq B.continuous (continuous_const.smul continuous_id)) ?_
    intro v
    apply ext_inner_right ℂ
    intro y
    exact hDense.induction_on y
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
      (hA v)
  let z : ℂ := (a : ℂ) - 1
  have hProj (x : H) : P x = z • x := by
    have h := congrArg (· - x) (hEq x)
    simpa only [B, add_apply, one_apply_eq_self, add_sub_cancel_left,
      z, sub_smul, one_smul] using h
  by_cases hz : z = 0
  · left
    refine (Submodule.eq_bot_iff W).mpr fun x hx => ?_
    have h := hProj x
    simpa only [P, W.starProjection_eq_self_iff.mpr hx, hz, zero_smul] using h
  · right
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    have h := W.smul_mem z⁻¹ (W.starProjection_apply_mem x)
    change z⁻¹ • P x ∈ W at h
    simpa only [hProj, smul_smul, inv_mul_cancel₀ hz, one_smul] using h

end Projection

namespace OperatorDeterminantSlice

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

private local instance : AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance : AddCommGroup (StableAutomorphicFunctions F n) := Submodule.addCommGroup _
private local instance (S : OperatorRealization F n) : AddCommGroup S.Space := Submodule.addCommGroup _

variable [CompactSpace (AdeleQuotient F)] {r : ℕ}
  (S : CuspidalOperatorRealization F r)
  (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
  (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
  (hb : ComputesBandInnerProduct S.realization b)

local notation "A" => adelicCompletion S χ hχ hSχ b hb

private theorem norm_eq_of_inner_self {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {x y : H}
    (h : ⟪x, x⟫ = ⟪y, y⟫) : ‖x‖ = ‖y‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) x, norm_eq_sqrt_re_inner (𝕜 := ℂ) y, h]

/-- The action of the supplied completion preserves its Hilbert norm. -/
theorem adelicCompletion_norm (g : AdelicGL F (r + 1)) (x : b.finiteForm.HilbertCompletion) :
    ‖(A).action g x‖ = ‖x‖ :=
  norm_eq_of_inner_self (x := (A).action g x) (y := x)
    ((adelicHilbertRepresentation_realizes S cuspidalHilbertOrbitCoefficient χ hχ hSχ b hb).2 g x x)

set_option maxHeartbeats 800000 in
/-- The adelic determinant-band completion is topologically irreducible. -/
theorem adelicCompletion_irreducible :
    Langlands.Analysis.IsIrreducibleSubrepresentation
      (Langlands.Archimedean.linearRepresentation (A).action)
      (⊤ : Submodule ℂ b.finiteForm.HilbertCompletion) := by
  let H := b.finiteForm.HilbertCompletion
  let j : S.Space →ₗ[ℂ] H := b.finiteForm.toHilbert
  let π : AdelicGL F (r + 1) →* (H →L[ℂ] H) := (A).action
  let ρ := S.realization.finiteRepresentation
  let κ := S.realization.compactRepresentation
  let d (a : EnvelopingAlgebra F (r + 1)) (v : S.Space) := S.realization.envelopingAction a v
  let D (X : RealLieAlgebra F (r + 1)) : Module.End ℂ S.Space :=
    S.realization.envelopingAction (envelopingGenerator F (r + 1) (complexify F (r + 1) X))
  let : Nontrivial H := b.finiteForm.toHilbert_injective.nontrivial
  have hC : JointFiniteCoefficientLifts π (AdelicGL.ofInfinite F (r + 1)) j d := (A).coefficients
  have hn : ∀ (g : AdelicGL F (r + 1)) (x : H), ‖π g x‖ = ‖x‖ :=
    adelicCompletion_norm S χ hχ hSχ b hb
  have hF (g : FiniteAdelicGL F (r + 1)) (v : S.Space) :
      π (AdelicGL.ofFinite F (r + 1) g) (j v) = j (ρ g v) :=
    ((A).boundedCompatibility.1 g (j v)).trans (b.completedFiniteOperator_toHilbert g v)
  have hK (k : standardInfiniteCompact F (r + 1)) (v : S.Space) :
      π (AdelicGL.ofInfinite F (r + 1) k.val) (j v) = j (κ k v) :=
    ((A).boundedCompatibility.2 k (j v)).trans (b.completedCompactOperator_toHilbert k v)
  have hD (X : RealLieAlgebra F (r + 1)) (v : S.Space) : D X v = realD d X v := rfl
  have hinner (x y : S.Space) : ⟪j x, j y⟫ = b.finiteForm.inner x y :=
    b.finiteForm.inner_toHilbert x y
  exact isIrreducibleSubrepresentation_top_of_unique_form (F := F) (n := r + 1)
    (V := S.Space) (H := H) (ρ := ρ) (κ := κ) π j d hC hn hF hK
    b.finiteForm.toHilbert_injective b.finiteForm.denseRange_toHilbert D hD b hinner
    (fun c => b.exists_pos_scalar c S.irreducible S.isJointlyAdmissible)

/-- The irreducibility result for the specified determinant-band forms. -/
theorem cuspidalBandIrreducibility : CuspidalBandIrreducibilityStatement :=
  fun _ _ _ _ _ S χ hχ hSχ b hb => adelicCompletion_irreducible S χ hχ hSχ b hb

end OperatorDeterminantSlice

end Langlands.Automorphic
