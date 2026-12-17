import Langlands.Ngo.KostantToral

/-! # Dilation of invariant functions via Chevalley restriction -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Polynomial
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
universe u
namespace Langlands.Ngo.Kostant

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

private def dilation (P : Lie.functionAlgebra G) : Polynomial (Lie.functionAlgebra G) :=
  let R := Lie.functionAlgebra G
  let x := (Lie.evaluation G (Polynomial R)).symm (CAlgHom (R := k))
  Lie.evaluation G (Polynomial R) ((X : Polynomial R) • x) P

private lemma dilation_eval (P : Lie.functionAlgebra G) (x : Additive (lieKernel G A))
    (z : A) (f : Polynomial (Lie.functionAlgebra G) →ₐ[k] A)
    (hc : ∀ r, f (C r) = Lie.evaluation G A x r) (hz : f X = z) :
    f (dilation P) = Lie.evaluation G A (z • x) P := by
  let R := Lie.functionAlgebra G
  let y := (Lie.evaluation G (Polynomial R)).symm (CAlgHom (R := k))
  have h : lieKernelMapLinear G f y = x := by
    apply (Lie.evaluation G A).injective
    apply AlgHom.ext
    intro r
    rw [← eval_map]
    unfold y
    rw [Equiv.apply_symm_apply]
    exact hc r
  change f (Lie.evaluation G (Polynomial R) ((X : Polynomial R) • y) P) = _
  rw [eval_map, map_smulₛₗ, h]
  change Lie.evaluation G A (f X • x) P = _
  rw [hz]

private lemma dilation_map (P : Lie.functionAlgebra G) (x : Additive (lieKernel G A)) :
    mapAlgHom (Lie.evaluation G A x) (dilation P) =
      Lie.evaluation G (Polynomial A) ((X : Polynomial A) •
        lieKernelMapLinear G (CAlgHom (R := k)) x) P := by
  refine dilation_eval P _ _ _ (fun r => ?_) (by simp)
  rw [← eval_map]
  simp only [coe_mapAlgHom, map_C]
  rfl

private lemma invariant_aux (P : adjointInvariants G) (f : A →ₐ[k] B) (z : B)
    (g : Lie.AffinePoints G A) (x : Additive (lieKernel G A)) :
    Lie.evaluation G B (z • lieKernelMapLinear G f (adjoint G A g x)) P.val =
      Lie.evaluation G B (z • lieKernelMapLinear G f x) P.val := by
  rw [adjoint_naturality, ← (adjoint G B (Lie.affineMap G f g)).map_smul]
  exact P.property B _ _

private lemma dilation_invariant (P : adjointInvariants G) (n : ℕ) :
    (dilation P.val).coeff n ∈ adjointInvariants G := by
  intro A _ _ g x
  rw [← coeff_mapAlgHom_apply, ← coeff_mapAlgHom_apply, dilation_map, dilation_map]
  exact congrArg (fun q : Polynomial A => q.coeff n)
    (invariant_aux P CAlgHom X g x)

variable {κ : Type} [Fintype κ]

set_option maxHeartbeats 600000 in
/-- A test on the universal toral vector detects equality of invariant functions. -/
private lemma invariant_dilation (v : κ → Additive (lieKernel G k))
    (hinj : Function.Injective ((Lie.evaluation G (MvPolynomial κ k) (combine v MvPolynomial.X)).comp
      (adjointInvariants G).val)) (P : adjointInvariants G) {d : ℕ}
    (hp : MvPolynomial.IsHomogeneous
      (Lie.evaluation G (MvPolynomial κ k) (combine v MvPolynomial.X) P.val) d) :
    dilation P.val = X ^ d * C P.val := by
  let R := MvPolynomial κ k
  let x : κ → R := MvPolynomial.X
  let t := combine v x
  let E := Lie.evaluation G R t
  have h : mapAlgHom E (dilation P.val) = mapAlgHom E (X ^ d * C P.val) := by
    rw [dilation_map, map_combine, ← combine_scale, map_mul, map_pow]
    let a : κ → Polynomial R := fun i => X * C (x i)
    let f : R →ₐ[k] Polynomial R := MvPolynomial.aeval a
    have hmap : lieKernelMapLinear G f t = combine v a := by
      rw [show t = combine v x from rfl, map_combine]
      congr 1
      funext i
      exact MvPolynomial.aeval_X a i
    change Lie.evaluation G (Polynomial R) (combine v a) P.val = _
    rw [← hmap, ← eval_map]
    have hC : MvPolynomial.aeval (R := k) (fun i => C (x i)) = CAlgHom (A := R) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [MvPolynomial.aeval_X]
      rfl
    have hs := homogeneous_scale (w := (1 : κ → ℕ)) hp (fun i => C (x i)) X
    rw [hC] at hs
    simp only [Pi.one_apply, pow_one] at hs
    simp only [coe_mapAlgHom, map_X, map_C]
    exact hs
  ext n
  have hn : (X ^ d * C P.val).coeff n ∈ adjointInvariants G := by
    rw [mul_comm, coeff_C_mul_X_pow]
    split
    · exact P.property
    · exact (adjointInvariants G).zero_mem
  apply congrArg Subtype.val (hinj (a₁ := ⟨_, dilation_invariant P n⟩) (a₂ := ⟨_, hn⟩) ?_)
  exact (coeff_mapAlgHom_apply E _ n).symm.trans
    ((congrArg (·.coeff n) h).trans (coeff_mapAlgHom_apply E _ n))

/-- Dilation acts with the degree of the restriction to the torus, over arbitrary algebras. -/
theorem invariant_scale (v : κ → Additive (lieKernel G k))
    (hinj : Function.Injective ((Lie.evaluation G (MvPolynomial κ k) (combine v MvPolynomial.X)).comp
      (adjointInvariants G).val)) (P : adjointInvariants G) {d : ℕ}
    (hp : MvPolynomial.IsHomogeneous
      (Lie.evaluation G (MvPolynomial κ k) (combine v MvPolynomial.X) P.val) d)
    (x : Additive (lieKernel G A)) (z : A) :
    Lie.evaluation G A (z • x) P.val = z ^ d * Lie.evaluation G A x P.val := by
  let f := ((aeval z : Polynomial A →ₐ[A] A).restrictScalars k).comp
    (mapAlgHom (Lie.evaluation G A x))
  have hc (r : Lie.functionAlgebra G) : f (C r) = Lie.evaluation G A x r := by simp [f]
  have hz : f X = z := by simp [f]
  rw [← dilation_eval P.val x z f hc hz, invariant_dilation v hinj P hp,
    map_mul, map_pow, hz, hc]

end Langlands.Ngo.Kostant
