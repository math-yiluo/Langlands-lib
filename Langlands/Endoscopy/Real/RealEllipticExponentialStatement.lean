import Langlands.Endoscopy.Real.RealEllipticConeStatement
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # Real exponentials and local saturation of the principal section -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticFiltration EllipticKilling EllipticTriple EllipticPosition EllipticVector
  EllipticSpin EllipticWord EllipticSplitting EllipticToral EllipticKernel EllipticCone
  EllipticDescent NormedSpace Filter Topology

open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The exponential of a real skew element is a real special isometry. -/
def RealEllipticExponentialStatement : Prop :=
  ∀ (m : ℕ) (X : algebra m), Rational X →
    EllipticFiltration.Isometry (exp (matrix X)) ∧ (exp (matrix X)).det = 1 ∧
    ∀ i j, star (exp (matrix X) (realIndex m i) (realIndex m j)) = exp (matrix X) i j

namespace EllipticExponential

universe u

variable {m : ℕ} [NeZero m]

theorem negative {x : Point (X m)} (hx : project x = 1) (hn : x ≠ 1) :
    x (Multiplicative.ofAdd (halfSum m)) = -1 := by
  have he (i : EvenOrthogonal.Half m) : x (Multiplicative.ofAdd (axis i)) = 1 := congrFun hx i
  have hs : x (Multiplicative.ofAdd (halfSum m)) ^ 2 = 1 := by
    rw [← map_pow, square_halfSum, map_prod]; simp [he]
  have hv := congrArg (fun z : ℂˣ => z.val) hs
  simp only [Units.val_pow_eq_pow_val, Units.val_one] at hv
  rcases sq_eq_one_iff.mp hv with h | h
  · exfalso
    apply hn
    have hu (i : EvenOrthogonal.Half m) : x (Multiplicative.ofAdd (coordinate i)) = 1 := by
      cases i with
      | none => exact Units.ext h
      | some i => exact he _
    rw [← point_product x]
    simp [hu]
  exact Units.ext h

theorem only_one {x y : Point (X m)} (hx : project x = 1) (hy : project y = 1)
    (hn : x ≠ 1) (hn' : y ≠ 1) : x = y := by
  have he (i : EvenOrthogonal.Half m) : x (Multiplicative.ofAdd (coordinate i)) =
      y (Multiplicative.ofAdd (coordinate i)) := by
    cases i with
    | none => exact (negative hx hn).trans (negative hy hn').symm
    | some i => exact congrFun (hx.trans hy.symm) (some i)
  rw [← point_product x, ← point_product y]
  simp_rw [he]

variable {G : Type u} [Group G] {ρ : G →* Mat m} {ι : Point (X m) →* G}

theorem central (t : VectorTorus ρ ι) (u : Point (X m)) (hu : project u = 1) (g : G) :
    Commute g (ι u) := by
  by_cases he : ι u = 1
  · rw [he]; exact Commute.one_right _
  have hp : ρ (ι u) = 1 := by
    rw [t.weights, hu]
    have e : torus (m := m) 1 = fun _ => 1 := by funext i; cases i <;> simp [torus]
    rw [e, Matrix.diagonal_one]
  obtain ⟨v,hv,hv'⟩ := kernel_difference t
    (show ρ (g * ι u * g⁻¹) = ρ 1 by rw [map_mul, map_mul, hp, mul_one, ← map_mul, mul_inv_cancel])
  rw [one_mul] at hv
  have hvn : v ≠ 1 := by
    intro h
    apply he
    rw [h, map_one] at hv
    exact mul_left_cancel ((mul_inv_eq_one.mp hv).trans (mul_one g).symm)
  rw [only_one hv' hu hvn (by rintro rfl; exact he (map_one _))] at hv
  exact mul_inv_eq_iff_eq_mul.mp hv

theorem same_square (t : VectorTorus ρ ι) {g h : G} (he : ρ g = ρ h) : g ^ 2 = h ^ 2 := by
  obtain ⟨u,rfl,hu⟩ := kernel_difference t he
  rw [(central t u hu h).mul_pow, ← map_pow, square_eq (x := u) (y := 1) (by rw [hu, map_one]),
    map_pow, map_one, one_pow, mul_one]

/-- Surjectivity is imposed only on complex points. -/
def Covers (ρ : G →* Mat m) : Prop :=
  ∀ B, EllipticFiltration.Isometry B → B.det = 1 → ∃ g, ρ g = B

variable {U V : Subgroup G} {S A : MulAut G} {τ F : algebra m → algebra m}

theorem lift_exp (h : RealEllipticExponentialStatement) (t : VectorTorus ρ ι)
    (a : Actions ρ matrix U V S A τ F) (hs : Covers ρ) (X : algebra m) (hx : Rational X) :
    ∃ q : G, S q = q ∧ ρ q = exp (matrix X) ∧ ρ q⁻¹ = exp (-matrix X) := by
  let Y := (2 : ℂ)⁻¹ • X
  have hm : matrix Y = (2 : ℂ)⁻¹ • matrix X := map_smul LinearMap.toMatrix' _ X.val
  have hr : Rational Y := by
    intro i j
    simp only [hm, Matrix.smul_apply, smul_eq_mul, star_mul, hx i j, star_inv₀, star_ofNat, mul_comm]
  obtain ⟨hi,hd,hf⟩ := h m Y hr
  obtain ⟨g,hg⟩ := hs _ hi hd
  have he : ρ (S g) = ρ g := by ext i j; rw [a.real, hg, hf]
  have hp : ρ (g ^ 2) = exp (matrix X) := by
    rw [map_pow, hg, sq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), hm, ← add_smul,
      show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
  refine ⟨g ^ 2, by rw [map_pow, same_square t he], hp, ?_⟩
  have hv : ρ (g ^ 2) * exp (-matrix X) = 1 := by
    rw [hp, ← Matrix.exp_add_of_commute _ _ (Commute.refl (matrix X)).neg_right, add_neg_cancel, exp_zero]
  rw [← one_mul (exp _), ← map_one ρ, ← inv_mul_cancel (g ^ 2), map_mul, mul_assoc, hv, mul_one]

/-- The auxiliary variable in a complement to `R` makes the derivative onto the ambient
algebra. For outputs in `R` this variable must vanish. -/
theorem saturation {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [FiniteDimensional ℝ D]
    (R C : Submodule ℝ D) (f : D)
    (ht : ∀ T ∈ R, ∃ X ∈ R, ∃ Y ∈ C, X * f - f * X + Y = T)
    (hs : ∀ X ∈ R, ∀ Y ∈ C, exp X * (f + Y) * exp (-X) ∈ R) :
    ∀ᶠ M in 𝓝 f, M ∈ R → ∃ X ∈ R, ∃ Y ∈ C, exp X * (f + Y) * exp (-X) = M := by
  obtain ⟨B,hB⟩ := R.exists_isCompl
  let P := R × C × B
  let := FiniteDimensional.complete ℝ D
  let := FiniteDimensional.complete ℝ P
  let x : P →L[ℝ] D := R.subtypeL.comp (ContinuousLinearMap.fst ℝ R (C × B))
  let snd := ContinuousLinearMap.snd ℝ R (C × B)
  let y : P →L[ℝ] D := C.subtypeL.comp ((ContinuousLinearMap.fst ℝ C B).comp snd)
  let b : P →L[ℝ] D := B.subtypeL.comp ((ContinuousLinearMap.snd ℝ C B).comp snd)
  let Φ (z : P) := exp (x z) * (f + y z) * exp (-x z) + b z
  have he (L : P →L[ℝ] D) : HasStrictFDerivAt (fun z => exp (L z)) L 0 := by
    have h : HasStrictFDerivAt exp (1 : D →L[ℝ] D) (L 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    exact (h.comp (0 : P) L.hasStrictFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hd := (((he x).fun_mul' (y.hasStrictFDerivAt.const_add f)).fun_mul' (he (-x))).add
    (b.hasStrictFDerivAt (x := (0 : P)))
  have ho := hd.map_nhds_eq_of_surj (by
    apply LinearMap.range_eq_top.mpr
    intro M
    obtain ⟨T,hT,Z,hZ,rfl⟩ := Submodule.mem_sup.mp
      (show M ∈ R ⊔ B by rw [hB.sup_eq_top]; trivial)
    obtain ⟨X,hX,Y,hY,rfl⟩ := ht T hT
    let z : P := (⟨X,hX⟩,⟨Y,hY⟩,⟨Z,hZ⟩)
    refine ⟨z,?_⟩
    simp only [map_zero, exp_zero, add_zero, one_mul, one_smul, MulOpposite.op_one]
    change f * (-X) + (Y + X * f) + Z = _
    rw [mul_neg, sub_eq_add_neg]; abel)
  change Filter.map Φ (𝓝 0) = 𝓝 (Φ 0) at ho
  rw [show Φ 0 = f by simp [Φ]] at ho
  rw [← ho, Filter.eventually_map]
  refine Eventually.of_forall fun z hz => ⟨x z,z.1.property,y z,z.2.1.property,?_⟩
  have hb : b z ∈ R := by
    have h := R.sub_mem hz (hs (x z) z.1.property (y z) z.2.1.property)
    unfold Φ at h
    rwa [add_sub_cancel_left] at h
  unfold Φ
  rw [Submodule.disjoint_def.mp hB.disjoint _ hb z.2.2.property, add_zero]

omit [NeZero m] in
theorem matrix_add (X Y : algebra m) : matrix (X + Y) = matrix X + matrix Y :=
  map_add LinearMap.toMatrix' X.val Y.val

omit [NeZero m] in
theorem rational_add {X Y : algebra m} (hx : Rational X) (hy : Rational Y) : Rational (X + Y) := by
  intro i j
  rw [matrix_add, Matrix.add_apply, star_add, hx, hy, Matrix.add_apply]

/-- The real matrices centralizing `E` in the skew Lie algebra. Taking `E = 0` gives
the entire real form. -/
def space (E : algebra m) : Submodule ℝ (Mat m) where
  carrier := {M | ∃ X : algebra m, Rational X ∧ ⁅E,X⁆ = 0 ∧ matrix X = M}
  zero_mem' := by
    have he : matrix (0 : algebra m) = 0 := map_zero LinearMap.toMatrix'
    exact ⟨0,by intro i j; simp [he],lie_zero _,he⟩
  add_mem' := by
    rintro _ _ ⟨X,hX,hx,rfl⟩ ⟨Y,hY,hy,rfl⟩
    exact ⟨X + Y,rational_add hX hY,by rw [lie_add,hx,hy,zero_add],matrix_add _ _⟩
  smul_mem' := by
    rintro c _ ⟨X,hX,hx,rfl⟩
    have he : matrix ((c : ℂ) • X) = (c : ℂ) • matrix X := map_smul LinearMap.toMatrix' _ X.val
    refine ⟨(c : ℂ) • X,?_,by rw [lie_smul,hx,smul_zero],by rw [he,Complex.coe_smul]⟩
    intro i j
    rw [he,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,star_mul,hX,
      Complex.star_def,Complex.conj_ofReal,mul_comm]

variable [MulAction G (algebra m)] {E : algebra m}

theorem localCover (c : RealEllipticConeStatement) (e : RealEllipticExponentialStatement)
    (r : Realization ρ U V matrix) (t : VectorTorus ρ ι) (a : Actions ρ matrix U V S A τ F)
    (hs : Covers ρ) (p : Principal E) : LocalCover S E := by
  let f := nilpotent m
  have ht : ∀ T ∈ space (0 : algebra m), ∃ X ∈ space (0 : algebra m), ∃ Y ∈ space E,
      X * matrix f - matrix f * X + Y = T := by
    rintro _ ⟨T,hT,_,rfl⟩
    obtain ⟨X,Y,hX,hY,hc,he⟩ := c m E p T hT
    refine ⟨matrix X,⟨X,hX,zero_lie _,rfl⟩,matrix Y,⟨Y,hY,hc,rfl⟩,?_⟩
    rw [← matrix_lie, ← matrix_add, he]
  have hu : ∀ X ∈ space (0 : algebra m), ∀ Y ∈ space E,
      exp X * (matrix f + Y) * exp (-X) ∈ space (0 : algebra m) := by
    rintro _ ⟨X,hX,_,rfl⟩ _ ⟨Y,hY,_,rfl⟩
    obtain ⟨q,hq,hv,hi⟩ := lift_exp e t a hs X hX
    refine ⟨q • (f + Y),?_,zero_lie _,by rw [r.equivariant, hv, hi, matrix_add]⟩
    have hf : τ (f + Y) = f + Y := by
      apply r.faithful
      ext i j
      rw [a.realLie, rational_add p.lowering.quasi hY]
    intro i j
    rw [← a.realLie, a.real_smul r, hq, hf]
  filter_upwards [saturation _ _ _ ht hu] with M hM
  intro T he hT
  obtain ⟨_,⟨X,hX,_,rfl⟩,_,⟨Y,_,hy,rfl⟩,hm⟩ := hM ⟨T,hT,zero_lie _,he⟩
  obtain ⟨q,hq,hv,hi⟩ := lift_exp e t a hs X hX
  refine ⟨q,f + Y,hq,by unfold Slice; rw [add_sub_cancel_left,hy],r.faithful ?_⟩
  rw [r.equivariant, hv, hi, matrix_add, he]
  exact hm

open EllipticSingular EllipticBigCell EllipticKostant

/-- The coadjoint limit criterion for triviality of the twisted splitting class. -/
theorem twisted (k : RealEllipticKillingStatement) (s : RealEllipticSingularStatement)
    (tr : RealEllipticTripleStatement) (c : RealEllipticConeStatement)
    (ex : RealEllipticExponentialStatement) (l : Lemmas.{u,0})
    {φ : Wall m → SL →* G} (d : Data ρ ι φ U V matrix) (a : Actions ρ matrix U V S A τ F)
    (hs : Covers ρ) {N : Subgroup G} (hn : N ≤ Subgroup.normalizer ι.range)
    (cover : OppositeCover U N V) {w : Fin m → ℝ} {H : algebra m}
    (ha : StrictAnti w) (hp : ∀ i, 0 < w i) (hc : CartanDual w H)
    {h : G} {D : Module.Dual ℂ (algebra m)} (hd : Represents D h H)
    (hr : τ (h • (-Complex.I • H)) = h • (-Complex.I • H))
    (hf : F (h • (-Complex.I • H)) = h • (-Complex.I • H)) (hl : InCone S D) :
    ∃ (b : Word m (count m)) (e : Fin (count m) ≃ Upper m),
      (∀ t, act b t.castSucc (coroot (b t).val) = coroot (e t)) ∧
      remaining (act b (Fin.last _)) = ∅ ∧ Trivial ι φ S A (-Complex.I • H) h b := by
  obtain ⟨E,p⟩ := tr m
  have he : D = killingForm ℂ (algebra m) (Complex.I • (h • (-Complex.I • H))) := by
    rw [← scalar d.lie, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact LinearMap.ext (hd.eq k d.lie)
  have ho := localCover c ex d.lie d.torus a hs p
  exact Meets.twisted k s l d a hn cover ha hp hc hd hr hf p
    (InCone.meets k d.lie d.torus a p ho hr he hl)

end EllipticExponential

end Langlands.Endoscopy.Real
