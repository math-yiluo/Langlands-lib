import Langlands.Shimura.PEL.HarrisKottwitzCornerDeterminant
import Langlands.Shimura.PEL.HarrisKottwitzOrderSplit

/-! # Computing the determinant of a split action in corner coordinates -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Module

section
variable {k X S : Type*} [Field k] [AddCommGroup X] [Module k X] [DecidableEq S] {n : ℕ}
  (a : (S → Matrix (Fin n) (Fin n) k) →ₐ[k] Module.End k X)

private theorem splitUnit_apply_apply (s t : S) (i j l m : Fin n) (v : X) :
    a (splitUnit k s i j) (a (splitUnit k t l m) v) =
      if s = t ∧ j = l then a (splitUnit k s i m) v else 0 := by
  rw [← Module.End.mul_apply, ← map_mul]
  by_cases h : s = t ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl⟩]
    congr 2
    funext u
    by_cases hu : u = s <;> simp [splitUnit, hu]
  · have hz : splitUnit k s i j * splitUnit k t l m = 0 := by
      funext u
      by_cases hu : u = s
      · subst u
        by_cases ht : s = t
        · subst t
          have hj : j ≠ l := fun e => h ⟨rfl, e⟩
          simp [splitUnit, Matrix.single_mul_single_of_ne _ _ _ _ hj]
        · simp [splitUnit, ht]
      · simp [splitUnit, hu]
    rw [ite_eq_right h, hz, map_zero, LinearMap.zero_apply]

private theorem splitUnit_mul_row (s : S) (i j : Fin n) (x : S → Matrix (Fin n) (Fin n) k) :
    splitUnit k s i j * x = ∑ l, x s j l • splitUnit k s i l := by
  funext t
  by_cases ht : t = s
  · subst t
    ext r c
    by_cases hr : r = i
    · subst r
      simp [splitUnit, Finset.sum_apply, Matrix.sum_apply, Matrix.single_apply]
    · simp [splitUnit, Finset.sum_apply, Matrix.sum_apply, Ne.symm hr,
        Matrix.single_mul_apply_of_ne _ _ _ _ _ hr]
  · simp [splitUnit, ht, Finset.sum_apply]

private theorem sum_splitUnit_apply [Fintype S] (v : X) :
    ∑ s, ∑ j : Fin n, a (splitUnit k s j j) v = v := by
  have h : (∑ s : S, ∑ j : Fin n, splitUnit k s j j) = 1 := by
    funext t
    simp only [Finset.sum_apply, splitUnit, Pi.single_apply]
    rw [Finset.sum_eq_single t]
    · simp [Matrix.sum_single_one]
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  simpa only [map_sum, LinearMap.sum_apply, map_one, Module.End.one_apply] using
    congrArg (fun z => a z v) h

set_option maxHeartbeats 600000 in
/-- Corner coordinates collect one standard column per basis vector of each chosen image. -/
private theorem exists_corner_coordinates [Module.Finite k X] [Fintype S]
    (w : S → ℕ) (i : S → Fin n)
    (h : ∀ s, finrank k (LinearMap.range (a (splitUnit k s (i s) (i s)))) = w s) :
    ∃ e : X ≃ₗ[k] ((Σ s, Fin (w s)) → Fin n → k),
      ∀ x v q, e (a x v) q = Matrix.toLin' (x q.1) (e v q) := by
  let C (s : S) := LinearMap.range (a (splitUnit k s (i s) (i s)))
  let b (s : S) : C s ≃ₗ[k] (Fin (w s) → k) := (finBasisOfFinrankEq k _ (h s)).equivFun
  let p (s : S) (j : Fin n) : X →ₗ[k] C s :=
    (a (splitUnit k s (i s) j)).codRestrict (C s) fun v =>
      ⟨a (splitUnit k s (i s) j) v, by simp [splitUnit_apply_apply]⟩
  let lift (y : (Σ s, Fin (w s)) → Fin n → k) (s : S) (j : Fin n) : C s :=
    (b s).symm (fun r => y ⟨s, r⟩ j)
  let assemble (y : (Σ s, Fin (w s)) → Fin n → k) :=
    ∑ s, ∑ j, a (splitUnit k s j (i s)) (lift y s j)
  have hp (y) (s : S) (j : Fin n) : p s j (assemble y) = lift y s j := by
    apply Subtype.ext
    change a (splitUnit k s (i s) j) (assemble y) = _
    simp only [assemble, map_sum, splitUnit_apply_apply]
    rw [Finset.sum_eq_single s]
    · simp only [true_and, eq_self, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      obtain ⟨v, hv⟩ := (lift y s j).property
      rw [← hv]
      simp [splitUnit_apply_apply]
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  let e : X ≃ₗ[k] ((Σ s, Fin (w s)) → Fin n → k) :=
    { toFun := fun v q j => b q.1 (p q.1 j v) q.2
      invFun := assemble
      left_inv := by
        intro v
        have hl (s : S) (j : Fin n) :
            lift (fun q l => b q.1 (p q.1 l v) q.2) s j = p s j v :=
          (b s).symm_apply_apply (p s j v)
        simp only [assemble, hl]
        change ∑ s, ∑ j, a (splitUnit k s j (i s)) (a (splitUnit k s (i s) j) v) = v
        simp [splitUnit_apply_apply, sum_splitUnit_apply]
      right_inv := by
        intro y
        funext q j
        simp only [hp, lift, LinearEquiv.apply_symm_apply]
      map_add' := by intro u v; funext q j; simp
      map_smul' := by intro c v; funext q j; simp }
  refine ⟨e, ?_⟩
  intro x v q
  funext j
  have hx : p q.1 j (a x v) = ∑ l, x q.1 j l • p q.1 l v := by
    apply Subtype.ext
    change a (splitUnit k q.1 (i q.1) j) (a x v) = _
    rw [← Module.End.mul_apply, ← map_mul, splitUnit_mul_row]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Submodule.coe_sum, Submodule.coe_smul]
    rfl
  change b q.1 (p q.1 j (a x v)) q.2 = _
  rw [hx, map_sum, Finset.sum_apply, Matrix.toLin'_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

end

universe u v t

/-- One corner in each matrix factor determines the determinant on every element. -/
theorem det_of_finrank_corner : DetOfFinrankCornerStatement.{u, v, t} := by
  intro k X S _ _ _ _ _ _ n a w i h x
  obtain ⟨e, he⟩ := exists_corner_coordinates a w i h
  let f (q : Σ s, Fin (w s)) := Matrix.toLin' (x q.1)
  have hc : e.toLinearMap ∘ₗ a x ∘ₗ e.symm.toLinearMap =
      LinearMap.pi (fun q => (f q).comp (LinearMap.proj q)) := by
    apply LinearMap.ext
    intro y
    funext q
    change e (a x (e.symm y)) q = f q (y q)
    rw [he, e.apply_symm_apply]
  rw [← LinearMap.det_conj _ e, hc, LinearMap.det_pi, Fintype.prod_sigma]
  simp [f]

open NumberField IsLocalRing KottwitzLocal KottwitzUnramified
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
open scoped Langlands.PrimeLocalIntegers Classical
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra (PrimeLocalIntegers p) k]
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] {j : L →+* K} {τ₀ : L →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
  (r : ResidueField (geometricIntegers p) →+* k)
  (H : Dat.CompletedOrderChart) (hu : IsUnramifiedAt (rationalPrimePlace p) K)
  {T : Type} [AddCommGroup T] [Module k T] [Module.Finite k T]
  (b : Dat.order →+* Module.End k T) (w : (K →+* ℂ) → ℕ) (i : (K →+* ℂ) → Fin n)
  (h : ∀ s, finrank k (LinearMap.range
    (splitAction B r H hu b (splitUnit k s (i s) (i s)))) = w s)

include h in
/-- The split action of the order has the determinant exponents given by its corners. -/
theorem det_splitAction_of_corner (x : (K →+* ℂ) → Matrix (Fin n) (Fin n) k) :
    LinearMap.det (splitAction B r H hu b x) = ∏ s, (x s).det ^ w s :=
  det_of_finrank_corner (splitAction B r H hu b) w i h x

include h in
/-- Determinant on every linear combination of a finite family from the order. -/
theorem det_orderReduction_of_corner {I : Type} [Fintype I] (a : I → Dat.order) (z : I → k) :
    LinearMap.det (∑ t, z t • b (a t)) =
      ∏ s : K →+* ℂ, (∑ t, z t • orderReduction B r H (a t) s).det ^ w s := by
  simpa only [map_sum, map_smul, splitAction_reduction, Finset.sum_apply, Pi.smul_apply] using
    det_splitAction_of_corner B r H hu b w i h (∑ t, z t • orderReduction B r H (a t))

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
