import Langlands.Ngo.KostantScaling
import Langlands.GroupScheme.SplitExistence.LieWeights
import Mathlib.Algebra.Polynomial.Laurent

/-! # Principal dilation and contraction along the lowering direction -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Opposite
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
universe u
namespace Langlands.Ngo.Kostant

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  {κ : Type} [Fintype κ] (p : SplitPinning G)

lemma minus_grade : principalMinus p ∈ principalGrade p (-1) := by
  unfold principalMinus
  split
  · rename_i h
    exact h.choose_spec.1
  · exact Submodule.zero_mem _

private def actPoint (t : Aˣ) : Lie.AffinePoints G A :=
  (Gm.affinePointsEquiv (R := CommRingCat.of A)
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))).hom).symm t ≫ p.positiveGm.hom.hom

private lemma act_grade (t : Aˣ) (n : ℤ) {x : Additive (lieKernel G k)}
    (hx : x ∈ principalGrade p n) :
    adjoint G A (actPoint p t) (extend A x) =
      (↑((t ^ p.positiveScale.toNat) ^ n) : A) • extend A x := by
  rw [principalGrade_eq_weightSpace_positiveGm] at hx
  let u := (Gm.affinePointsEquiv (R := CommRingCat.of A)
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))).hom).symm t
  refine (hx A u).trans ?_
  rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
  have hu := (Gm.affinePointsEquiv (R := CommRingCat.of A)
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))).hom).apply_symm_apply t
  refine (congrArg (fun z : Aˣ => (↑(z ^ (p.positiveScale * n)) : A) • extend A x) hu).trans ?_
  rw [zpow_mul, ← zpow_natCast, Int.toNat_of_nonneg p.positiveScale_pos.le]

private lemma act_lower (t : Aˣ) :
    adjoint G A (actPoint p t) (extend A (principalMinus p)) =
      (↑((t ^ p.positiveScale.toNat)⁻¹) : A) • extend A (principalMinus p) := by
  rw [act_grade p t (-1) (minus_grade p), zpow_neg_one]

private lemma act_toral {v : κ → Additive (lieKernel G k)} (hv : ∀ i, v i ∈ principalGrade p 0)
    (t : Aˣ) (a : κ → A) :
    adjoint G A (actPoint p t) (combine v a) = combine v a := by
  unfold combine
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, act_grade p t 0 (hv i), zpow_zero, Units.val_one, one_smul]

private lemma act_graded {c : κ → Additive (lieKernel G k)} {h : κ → ℕ}
    (hc : ∀ i, c i ∈ principalGrade p (h i)) (t : Aˣ) (a : κ → A) :
    ((t : A) ^ p.positiveScale.toNat) • adjoint G A (actPoint p t) (combine c a) =
      combine c (fun i => ((t : A) ^ p.positiveScale.toNat) ^ (h i + 1) * a i) := by
  unfold combine
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, act_grade p t _ (hc i), zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, smul_smul, smul_smul]
  dsimp only
  rw [pow_succ]
  congr 1
  ring

/-- The affine family with slice and toral variables. -/
def family (c v : κ → Additive (lieKernel G k)) (a b : κ → A) : Additive (lieKernel G A) :=
  extend A (principalMinus p) + combine c a + combine v b

lemma map_family (f : A →ₐ[k] B) (c v : κ → Additive (lieKernel G k)) (a b : κ → A) :
    lieKernelMapLinear G f (family p c v a b) =
      family p c v (fun i => f (a i)) (fun i => f (b i)) := by
  rw [family, family, map_add, map_add, map_extend, map_combine, map_combine]

private lemma family_scale_unit {c v : κ → Additive (lieKernel G k)} {h : κ → ℕ}
    (hc : ∀ i, c i ∈ principalGrade p (h i)) (hv : ∀ i, v i ∈ principalGrade p 0)
    (t : Aˣ) (a b : κ → A) :
    let z := (t : A) ^ p.positiveScale.toNat
    family p c v (fun i => z ^ (h i + 1) * a i) (fun i => z * b i) =
      z • adjoint G A (actPoint p t) (family p c v a b) := by
  dsimp only [family]
  rw [map_add, map_add, smul_add, smul_add, act_graded p hc, act_toral p hv,
    combine_scale, act_lower, smul_smul, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

private lemma contract_unit {v : κ → Additive (lieKernel G k)}
    (hv : ∀ i, v i ∈ principalGrade p 0) (P : adjointInvariants G) (t : Aˣ) (b : κ → A) :
    Lie.evaluation G A (((t : A) ^ p.positiveScale.toNat) • extend A (principalMinus p) +
      combine v b) P.val = Lie.evaluation G A (extend A (principalMinus p) + combine v b) P.val := by
  have eq := P.property A (actPoint p t⁻¹) (extend A (principalMinus p) + combine v b)
  rw [map_add, act_lower, inv_pow, inv_inv, Units.val_pow_eq_pow_val, act_toral p hv] at eq
  exact eq

private lemma extend_X (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (f : Polynomial A →ₐ[k] B),
      Function.Injective f ∧ IsUnit (f Polynomial.X) := by
  refine ⟨LaurentPolynomial A, inferInstance, inferInstance,
    Polynomial.toLaurentAlg.restrictScalars k, Polynomial.toLaurent_injective, ?_⟩
  change IsUnit (Polynomial.toLaurent (Polynomial.X : Polynomial A))
  rw [Polynomial.toLaurent_X]
  exact LaurentPolynomial.isUnit_T _

set_option maxHeartbeats 600000 in
/-- Contract the lowering term with the inverse principal cocharacter. -/
theorem contract {v : κ → Additive (lieKernel G k)}
    (hv : ∀ i, v i ∈ principalGrade p 0) (P : adjointInvariants G) (b : κ → A) :
    Lie.evaluation G A (extend A (principalMinus p) + combine v b) P.val =
      Lie.evaluation G A (combine v b) P.val := by
  let s := p.positiveScale.toNat
  have hs : 0 < s := by have := p.positiveScale_pos; unfold s; omega
  let y (i : κ) := Polynomial.C (b i)
  have eq : Lie.evaluation G (Polynomial A)
      (((Polynomial.X : Polynomial A) ^ s) • extend (Polynomial A) (principalMinus p) +
        combine v y) P.val = Lie.evaluation G (Polynomial A)
          (extend (Polynomial A) (principalMinus p) + combine v y) P.val := by
    obtain ⟨B, _, _, f, hf, hx⟩ := extend_X k A
    apply hf
    rw [eval_map, eval_map, (lieKernelMapLinear G f).map_add, (lieKernelMapLinear G f).map_add,
      map_smulₛₗ, map_extend, map_combine]
    change Lie.evaluation G B (f (Polynomial.X ^ s) • _ + _) P.val = _
    rw [map_pow]
    exact contract_unit p hv P hx.unit _
  let f := (Polynomial.aeval 0 : Polynomial A →ₐ[A] A).restrictScalars k
  have hx : f (Polynomial.X ^ s) = 0 := by simp [f, hs.ne']
  have hy : (fun i => f (y i)) = b := by funext i; simp [f, y]
  have h := congrArg f eq.symm
  rw [eval_map, eval_map, (lieKernelMapLinear G f).map_add, (lieKernelMapLinear G f).map_add,
    map_smulₛₗ, map_extend, map_combine, hy] at h
  change _ = Lie.evaluation G A (f (Polynomial.X ^ s) • _ + _) P.val at h
  rw [hx, zero_smul, zero_add] at h
  exact h

variable {c v : κ → Additive (lieKernel G k)} {h : κ → ℕ} {d : ℕ}

private lemma scale_at_X (hc : ∀ i, c i ∈ principalGrade p (h i))
    (hv : ∀ i, v i ∈ principalGrade p 0) (P : adjointInvariants G)
    (hd : ∀ (B : Type u) [CommRing B] [Algebra k B] (x : Additive (lieKernel G B)) (z : B),
      Lie.evaluation G B (z • x) P.val = z ^ d * Lie.evaluation G B x P.val)
    (a b : κ → Polynomial A) :
    let z := (Polynomial.X : Polynomial A) ^ p.positiveScale.toNat
    Lie.evaluation G (Polynomial A)
      (family p c v (fun i => z ^ (h i + 1) * a i) (fun i => z * b i)) P.val =
      z ^ d * Lie.evaluation G (Polynomial A) (family p c v a b) P.val := by
  dsimp only
  obtain ⟨B, _, _, f, hf, hx⟩ := extend_X k A
  apply hf
  rw [map_mul, map_pow, map_pow, eval_map, eval_map, map_family, map_family]
  simp only [map_mul, map_pow]
  have hu : f Polynomial.X = hx.unit.val := rfl
  rw [hu, family_scale_unit p hc hv hx.unit, hd, P.property B]

open MvPolynomial

set_option maxHeartbeats 700000 in
/-- The weights on the slice are the heights shifted by one. Toral parameters have weight one. -/
theorem family_homogeneous {σ : Type} (w : σ → ℕ) (a b : κ → MvPolynomial σ k)
    (ha : ∀ i, IsWeightedHomogeneous w (a i) (h i + 1))
    (hb : ∀ i, IsWeightedHomogeneous w (b i) 1)
    (hc : ∀ i, c i ∈ principalGrade p (h i)) (hv : ∀ i, v i ∈ principalGrade p 0)
    (P : adjointInvariants G)
    (hd : ∀ (B : Type u) [CommRing B] [Algebra k B] (x : Additive (lieKernel G B)) (z : B),
      Lie.evaluation G B (z • x) P.val = z ^ d * Lie.evaluation G B x P.val) :
    IsWeightedHomogeneous w
      (Lie.evaluation G (MvPolynomial σ k) (family p c v a b) P.val) d := by
  have hs : 0 < p.positiveScale.toNat := by have := p.positiveScale_pos; omega
  apply weighted_of_scale w hs
  let R := MvPolynomial σ k
  let z := (Polynomial.X : Polynomial R) ^ p.positiveScale.toNat
  let f := aeval (R := k) (fun i => z ^ w i * Polynomial.C (X i : R))
  let g := Polynomial.CAlgHom (R := k) (A := R)
  have hg : aeval (R := k) (fun i => Polynomial.C (X i : R)) = g := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  have hfa : (fun i => f (a i)) = fun i => z ^ (h i + 1) * g (a i) := by
    funext i
    unfold f
    rw [homogeneous_scale (ha i), hg]
  have hfb : (fun i => f (b i)) = fun i => z * g (b i) := by
    funext i
    unfold f
    rw [homogeneous_scale (hb i), hg, pow_one]
  change f (Lie.evaluation G R (family p c v a b) P.val) =
    z ^ d * g (Lie.evaluation G R (family p c v a b) P.val)
  rw [eval_map, eval_map, map_family, map_family, hfa, hfb]
  exact scale_at_X p hc hv P hd _ _

end Langlands.Ngo.Kostant
