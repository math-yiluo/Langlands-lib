import Langlands.Ngo.PrincipalToralInvariants
import Langlands.Ngo.PrincipalHeightProof
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.GmBasePointCharacter

/-! # Constancy of the characteristic on a homogeneous line -/

noncomputable section

universe u
open CategoryTheory Opposite AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Polynomial

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Ngo
namespace PrincipalToralInvariants

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom]

local notation "L" => Additive (lieKernel G k)

private theorem pow_surj [IsAlgClosed k] (c : k) (hc : c ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ a : kˣ, ((a ^ n : kˣ) : k) = c := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  have h : b ≠ 0 := fun e => hc (by rw [← hb, e, zero_pow hn.ne'])
  exact ⟨Units.mk0 b h, by simpa using hb⟩

private theorem zpow_surj [IsAlgClosed k] (c : k) (hc : c ≠ 0) (n : ℤ) (hn : n ≠ 0) :
    ∃ a : kˣ, ((a ^ n : kˣ) : k) = c := by
  cases n with
  | ofNat m =>
    obtain ⟨a, ha⟩ := pow_surj c hc m (Nat.pos_of_ne_zero fun h => hn (by rw [h]; rfl))
    exact ⟨a, by simpa using ha⟩
  | negSucc m =>
    obtain ⟨a, ha⟩ := pow_surj c hc (m + 1) (Nat.succ_pos _)
    refine ⟨a⁻¹, ?_⟩
    rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast,
      inv_pow, inv_inv]
    exact ha

variable (p : SplitPinning G)

private def scalePoint (a : kˣ) : Lie.AffinePoints G k :=
  GroupScheme.constantPoint (Gm (Spec (CommRingCat.of k))).toGrp (gmBasePoint a)
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) ≫ p.positiveGm.hom.hom

private theorem scale (a : kˣ) (n : ℤ) (v : L) (hv : v ∈ principalGrade p n) :
    adjoint G k (scalePoint p a) v = ((a ^ (p.positiveScale * n) : kˣ) : k) • v := by
  rw [principalGrade_eq_weightSpace_positiveGm] at hv
  have h := mem_weightSpace.mp hv k (GroupScheme.constantPoint
    (Gm (Spec (CommRingCat.of k))).toGrp (gmBasePoint a)
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))))
  have he : lieKernelMapLinear G (Algebra.ofId k k) v = v := by
    apply Additive.toMul.injective
    rw [lieKernelMapLinear_toMul, show Algebra.ofId k k = AlgHom.id k k by ext, lieKernelMap_id]
  rw [he, characterValue_powerHom_constantPoint_gmBasePoint] at h
  exact h

private theorem dilation [IsAlgClosed k] (t : L) (ht : t ∈ principalGrade p 0)
    (n : ℤ) (hn : n ≠ 0) (v : L) (hv : v ∈ principalGrade p n) (c : k) (hc : c ≠ 0) :
    ∃ g : Lie.AffinePoints G k, adjoint G k g t = t ∧ adjoint G k g v = c • v := by
  obtain ⟨a, ha⟩ := zpow_surj c hc _ (mul_ne_zero p.positiveScale_pos.ne' hn)
  exact ⟨scalePoint p a, by simpa using scale p a 0 t ht, by rw [scale p a n v hv, ha]⟩

/-- Restrict a polynomial function on the Lie algebra to the parametrized line `t + X • v`. -/
def line (t v : L) : Lie.functionAlgebra G →ₐ[k] k[X] :=
  let b := (Algebra.ofId k k[X]).toLinearMap
  SymmetricAlgebra.lift (b.comp (Lie.kernelFunctional G k t) +
    (Polynomial.X : k[X]) • b.comp (Lie.kernelFunctional G k v))

/-- Specializing the parameter to `c` gives evaluation at `t + c • v`. -/
theorem eval_line (t v : L) (c : k) :
    (Polynomial.aeval c).comp (line t v) = Lie.evaluation G k (t + c • v) := by
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext
  intro m
  change Polynomial.aeval c (line t v (SymmetricAlgebra.ι k _ m)) =
    Lie.evaluation G k (t + c • v) (SymmetricAlgebra.ι k _ m)
  rw [Lie.evaluation_ι, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  simp [line]
  exact mul_comm _ _

private theorem constant_of_nonzero [Infinite k] (q : k[X])
    (h : ∀ c : k, c ≠ 0 → Polynomial.aeval c q = Polynomial.aeval (1 : k) q) :
    Polynomial.aeval (1 : k) q = Polynomial.aeval (0 : k) q := by
  let r := q - Polynomial.C (Polynomial.aeval (1 : k) q)
  have hr : r * Polynomial.X = 0 := by
    apply Polynomial.funext
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · have he : Polynomial.eval c q = Polynomial.eval 1 q := by simpa using h c hc
      simp [r, he]
  have hz := (mul_eq_zero.mp hr).resolve_right Polynomial.X_ne_zero
  have hq : q = Polynomial.C (Polynomial.aeval (1 : k) q) := sub_eq_zero.mp hz
  simpa using (congrArg (Polynomial.aeval (0 : k)) hq).symm

private theorem invariant [IsAlgClosed k] (t v : L)
    (hd : ∀ c : k, c ≠ 0 → ∃ g : Lie.AffinePoints G k,
      adjoint G k g t = t ∧ adjoint G k g v = c • v) (f : adjointInvariants G) :
    Lie.evaluation G k (t + v) f.val = Lie.evaluation G k t f.val := by
  have he (c : k) : Polynomial.aeval c (line t v f.val) =
      Lie.evaluation G k (t + c • v) f.val := DFunLike.congr_fun (eval_line t v c) f.val
  have h := constant_of_nonzero (line t v f.val) (fun c hc => by
    obtain ⟨g, ht, hv⟩ := hd c hc
    have hg := f.property k g (t + v)
    rw [map_add, ht, hv] at hg
    rw [he, he, one_smul]
    exact hg)
  simpa only [he, one_smul, zero_smul, add_zero] using h

end PrincipalToralInvariants

open PrincipalToralInvariants in
/-- Nonzero dilations are conjugate, so polynomial invariants agree also at zero. -/
theorem principalToralInvariants : PrincipalToralInvariantsStatement.{u} := by
  intro k _ _ G _ p t ht n hn v hv
  have hd := dilation p t ht n hn v hv
  refine ⟨hd, fun χ hχ => ?_⟩
  obtain ⟨e, _, rfl⟩ := hχ
  have h (x : Additive (lieKernel G k)) :
      Lie.vectorPoints G k x ≫ characteristicMapOf p e =
        (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
          ((Lie.evaluation G k x).comp ((adjointInvariants G).val.comp e.symm.toAlgHom))).op := by
    rw [Lie.vectorPoints_apply, characteristicMapOf, ← Functor.map_comp]
    rfl
  rw [h, h]
  congr 3
  exact AlgHom.ext fun f => invariant t v hd (e.symm f)

end Langlands.Ngo
