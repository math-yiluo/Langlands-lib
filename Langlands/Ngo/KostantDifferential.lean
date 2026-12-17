import Langlands.Ngo.KostantAction
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.ScalarExtensionCoordinates

/-! # First variations of Lie algebra functions over arbitrary test rings -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme MvPolynomial
open scoped Langlands.GroupScheme.Lie.FieldLie
universe u
namespace Langlands.Ngo.Kostant

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {A : Type u} [CommRing A] [Algebra k A] {κ : Type}

open TrivSqZeroExt

def dual (a b : A) : DualNumber A := inl a + inr b

lemma dual_add (a b c d : A) : dual a b + dual c d = dual (a + c) (b + d) := by
  rw [dual, dual, dual, inl_add, inr_add, add_add_add_comm]

lemma dual_mul (a b c d : A) : dual a b * dual c d = dual (a * c) (a * d + c * b) := by
  apply TrivSqZeroExt.ext <;> simp [dual, MulOpposite.smul_eq_mul_unop, mul_comm b c]

lemma dual_snd (a b : A) : (dual a b).snd = b := by simp [dual]

def jet (x y : Additive (lieKernel G A)) : Additive (lieKernel G (DualNumber A)) :=
  lieKernelMapLinear G (inlAlgHom k A A) x +
    (inr 1 : DualNumber A) • lieKernelMapLinear G (inlAlgHom k A A) y

private lemma jet_generator (x y : Additive (lieKernel G A)) (m : Lie.identityCotangent G) :
    Lie.evaluation G (DualNumber A) (jet x y) (SymmetricAlgebra.ι k _ m) =
      dual (Lie.kernelFunctional G A x m) (Lie.kernelFunctional G A y m) := by
  have aux (z : Additive (lieKernel G A)) : Lie.kernelFunctional G (DualNumber A)
      (lieKernelMapLinear G (inlAlgHom k A A) z) m = inl (Lie.kernelFunctional G A z m) := by
    exact DFunLike.congr_fun (Lie.kernelFunctional_naturality G (inlAlgHom k A A) z) m
  rw [Lie.evaluation_ι, jet, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, aux, aux, smul_eq_mul, inr_mul_inl]
  simp [dual, MulOpposite.smul_eq_mul_unop]

/-- Linear dependence of the first variation on the tangent direction. -/
lemma differential (x : Additive (lieKernel G A)) (P : Lie.functionAlgebra G) :
    ∃ D : Additive (lieKernel G A) →ₗ[A] A, ∀ y,
      Lie.evaluation G (DualNumber A) (jet x y) P = dual (Lie.evaluation G A x P) (D y) := by
  induction P using SymmetricAlgebra.induction with
  | algebraMap r =>
    refine ⟨0, fun y => ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes, LinearMap.zero_apply, dual, inr_zero, add_zero]
    rfl
  | ι m =>
    let D : Additive (lieKernel G A) →ₗ[A] A := {
      toFun := fun z => Lie.kernelFunctional G A z m
      map_add' := fun z w => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun c z => by rw [map_smul, LinearMap.smul_apply]; rfl }
    refine ⟨D, fun y => ?_⟩
    rw [Lie.evaluation_ι G A x m]
    exact jet_generator x y m
  | mul p q ihp ihq =>
    obtain ⟨D, hD⟩ := ihp
    obtain ⟨E, hE⟩ := ihq
    refine ⟨Lie.evaluation G A x p • E + Lie.evaluation G A x q • D, fun y => ?_⟩
    rw [map_mul, hD, hE, dual_mul, map_mul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  | add p q ihp ihq =>
    obtain ⟨D, hD⟩ := ihp
    obtain ⟨E, hE⟩ := ihq
    refine ⟨D + E, fun y => ?_⟩
    rw [map_add, hD, hE, dual_add, map_add, LinearMap.add_apply]

def vary [DecidableEq κ] (a : κ → A) (j i : κ) := dual (a i) (if i = j then 1 else 0)

lemma vary_aeval [DecidableEq κ] (a : κ → A) (j : κ) (q : MvPolynomial κ k) :
    aeval (vary a j) q = dual (aeval a q) (aeval a (pderiv j q)) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [aeval_C, aeval_C, pderiv_C, map_zero, dual, inr_zero, add_zero]
    rfl
  | add p q hp hq => rw [map_add, hp, hq, dual_add, map_add, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X, vary, dual_mul, map_mul, aeval_X, Derivation.leibniz,
      pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
    simp [Pi.single_apply]

section Adjoint

variable [LocallyOfFiniteType G.X.hom]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma bracket_base (u x : Additive (lieKernel G k)) :
    adjoint G (DualNumber k) u.toMul.val (extend (DualNumber k) x) =
      extend (DualNumber k) x + (inr 1 : DualNumber k) • extend (DualNumber k) ⁅u,x⁆ := by
  let c := Lie.finiteCoordinates G
  let e := c.equiv (CommAlgCat.of (CommRingCat.of k) k)
  have hb : Lie.adjointDifferentialFamily c u (e x) = e ⁅u,x⁆ :=
    Lie.adjointDifferentialLieHom_apply_bracket c u x
  have ht : e.symm (Lie.adjointDifferentialFamily c u (e x)) = ⁅u,x⁆ := by
    rw [hb, LinearEquiv.symm_apply_apply]
  refine (Lie.adjoint_constant_eq c x.toMul u.toMul).trans ?_
  exact congrArg (fun y => extend (DualNumber k) x +
    (inr 1 : DualNumber k) • extend (DualNumber k) y) ht

lemma bracket_extend (u x : Additive (lieKernel G k)) :
    adjoint G (DualNumber A) (extend A u).toMul.val (extend (DualNumber A) x) =
      extend (DualNumber A) x + (inr 1 : DualNumber A) • extend (DualNumber A) ⁅u,x⁆ := by
  let f := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) (Algebra.ofId k A)
  have h := congrArg (lieKernelMapLinear G f) (bracket_base u x)
  rw [adjoint_naturality, map_add, map_smulₛₗ, map_extend, map_extend] at h
  have hf : f (inr 1) = inr 1 := TrivSqZeroExt.ext (map_zero (Algebra.ofId k A))
    (map_one (Algebra.ofId k A))
  change _ = _ + f (inr 1) • _ at h
  rw [hf] at h
  exact h

variable [Fintype κ]

omit [LocallyOfFiniteType G.X.hom] in
private lemma bracket_combine {B : Type u} [CommRing B] [Algebra k B]
    (u f : Additive (lieKernel G k)) (v : κ → Additive (lieKernel G k)) (b : κ → A)
    (g : A →ₐ[k] B) (ε : B) (s : Lie.AffinePoints G B)
    (hb : ∀ x : Additive (lieKernel G k), adjoint G B s (extend B x) =
      extend B x + ε • extend B ⁅u,x⁆) :
    lieKernelMapLinear G g (extend A f + combine v b) +
      ε • lieKernelMapLinear G g (extend A ⁅u,f⁆ + combine (fun i => ⁅u,v i⁆) b) =
        adjoint G B s (lieKernelMapLinear G g (extend A f + combine v b)) := by
  have h (a : κ → B) : adjoint G B s (combine v a) =
      combine v a + ε • combine (fun i => ⁅u,v i⁆) a := by
    unfold combine
    rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hb, smul_add, smul_comm (a i)]
  simp only [map_add, map_extend, map_combine, hb, h, smul_add]
  rw [add_add_add_comm]

/-- The differential of an adjoint invariant kills the infinitesimal orbit directions. -/
lemma differential_orbit (P : adjointInvariants G) (f u : Additive (lieKernel G k))
    (v : κ → Additive (lieKernel G k)) (b : κ → A)
    (D : Additive (lieKernel G A) →ₗ[A] A)
    (hD : ∀ y, Lie.evaluation G (DualNumber A) (jet (extend A f + combine v b) y) P.val =
      dual (Lie.evaluation G A (extend A f + combine v b) P.val) (D y)) :
    D (extend A ⁅u,f⁆ + combine (fun i => ⁅u,v i⁆) b) = 0 := by
  let g := inlAlgHom k A A
  let x := extend A f + combine v b
  let y := extend A ⁅u,f⁆ + combine (fun i => ⁅u,v i⁆) b
  have eq : jet x y = adjoint G (DualNumber A) (extend A u).toMul.val
      (lieKernelMapLinear G g x) := by
    exact bracket_combine u f v b g (inr 1 : DualNumber A) (extend A u).toMul.val
      (bracket_extend u)
  have he := hD y
  rw [show jet (extend A f + combine v b) y = _ from eq, P.property, ← eval_map] at he
  have hs := congrArg TrivSqZeroExt.snd he.symm
  rw [dual_snd] at hs
  exact hs

end Adjoint

end Langlands.Ngo.Kostant
