import Langlands.Endoscopy.Real.RealEllipticAdjoint

/-! # Semilinear involutions of the paired Clifford algebra -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal CliffordAlgebra

/-- An involution on the scalars together with an involution of the axes
preserving opposition and the filtration degree. -/
structure Symmetry (m : ℕ) where
  scalar : ℂ →+* ℂ
  perm : Equiv.Perm (Index m)
  scalar_inv : Function.Involutive scalar
  perm_inv : Function.Involutive perm
  swap (i) : perm i.swap = (perm i).swap
  degree (i) : EllipticFiltration.grade (perm i) = EllipticFiltration.grade i

namespace Symmetry

variable {m : ℕ} (s : Symmetry m)

def onSpace (x : Space m ℂ) : Space m ℂ := fun i => s.scalar (x (s.perm i))

theorem onSpace_inv (x : Space m ℂ) : s.onSpace (s.onSpace x) = x := by
  funext i
  simp only [onSpace, s.perm_inv i, s.scalar_inv (x i)]

theorem onSpace_add (x y : Space m ℂ) : s.onSpace (x + y) = s.onSpace x + s.onSpace y := by
  funext i
  simp [onSpace]

theorem onSpace_smul (z : ℂ) (x : Space m ℂ) : s.onSpace (z • x) = s.scalar z • s.onSpace x := by
  funext i
  simp [onSpace]

theorem onSpace_quad (x : Space m ℂ) : quad m (s.onSpace x) = s.scalar (quad m x) := by
  have h : (quad m).polarBilin (s.onSpace x) (s.onSpace x) = s.scalar ((quad m).polarBilin x x) := by
    rw [polar, polar, map_sum]
    refine Fintype.sum_equiv s.perm _ _ fun i => ?_
    simp only [onSpace, s.swap, map_mul]
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, map_add] at h
  linear_combination h / 2

private theorem lift_exists (B : Type) [Ring B] [Algebra ℂ B] (f : Space m ℂ → B)
    (ha : ∀ x y, f (x + y) = f x + f y) (hs : ∀ (z : ℂ) x, f (z • x) = z • f x)
    (hq : ∀ x, f x * f x = algebraMap ℂ B (quad m x)) :
    ∃ F : Cl m →+* B, (∀ z, F (algebraMap ℂ (Cl m) z) = algebraMap ℂ B z) ∧
      ∀ x, F (ι (quad m) x) = f x := by
  let u : Space m ℂ →ₗ[ℂ] B := ⟨⟨f,ha⟩,hs⟩
  exact ⟨(lift (quad m) ⟨u,hq⟩).toRingHom, (lift (quad m) ⟨u,hq⟩).commutes,
    lift_ι_apply u hq⟩

theorem exists_onCl : ∃ F : Cl m →+* Cl m,
    (∀ z, F (algebraMap ℂ (Cl m) z) = algebraMap ℂ (Cl m) (s.scalar z)) ∧
    ∀ x, F (ι (quad m) x) = ι (quad m) (s.onSpace x) := by
  have hs (z : ℂ) (x : Space m ℂ) : ι (quad m) (s.onSpace (z • x)) =
      s.scalar z • ι (quad m) (s.onSpace x) := by rw [onSpace_smul, map_smul]
  have hq (x : Space m ℂ) : ι (quad m) (s.onSpace x) * ι (quad m) (s.onSpace x) =
      algebraMap ℂ (Cl m) (s.scalar (quad m x)) := by rw [ι_sq_scalar, onSpace_quad]
  let := Algebra.compHom (Cl m) s.scalar
  exact lift_exists (Cl m) (fun x => ι (quad m) (s.onSpace x))
    (by intros; rw [onSpace_add, map_add]) hs hq

/-- Extension by the Clifford universal property with scalar action twisted by `s.scalar`. -/
def onCl : Cl m →+* Cl m := s.exists_onCl.choose

theorem onCl_scalar (z : ℂ) : s.onCl (algebraMap ℂ (Cl m) z) =
    algebraMap ℂ (Cl m) (s.scalar z) := s.exists_onCl.choose_spec.1 z

theorem onCl_vector (x : Space m ℂ) : s.onCl (ι (quad m) x) = ι (quad m) (s.onSpace x) :=
  s.exists_onCl.choose_spec.2 x

theorem onCl_inv (u : Cl m) : s.onCl (s.onCl u) = u := by
  induction u using CliffordAlgebra.induction with
  | algebraMap z => rw [onCl_scalar, onCl_scalar, s.scalar_inv z]
  | ι x => rw [onCl_vector, onCl_vector, onSpace_inv]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem onCl_reverse (u : Cl m) : reverse (s.onCl u) = s.onCl (reverse u) := by
  induction u using CliffordAlgebra.induction with
  | algebraMap z => rw [onCl_scalar, reverse.commutes, reverse.commutes, onCl_scalar]
  | ι x => rw [onCl_vector, reverse_ι, reverse_ι, onCl_vector]
  | mul x y hx hy => rw [map_mul, reverse.map_mul, reverse.map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem onCl_involute (u : Cl m) : involute (s.onCl u) = s.onCl (involute u) := by
  induction u using CliffordAlgebra.induction with
  | algebraMap z => rw [onCl_scalar, AlgHom.commutes, AlgHom.commutes, onCl_scalar]
  | ι x => rw [onCl_vector, involute_ι, involute_ι, map_neg, onCl_vector]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem onCl_commute (t : Symmetry m) (hz : Function.Commute s.scalar t.scalar)
    (hp : Function.Commute s.perm t.perm) : Function.Commute s.onCl t.onCl := by
  have he (x : Space m ℂ) : s.onSpace (t.onSpace x) = t.onSpace (s.onSpace x) := by
    funext i
    simp only [onSpace, hz _, hp i]
  intro u
  induction u using CliffordAlgebra.induction with
  | algebraMap z => rw [onCl_scalar, onCl_scalar, onCl_scalar, onCl_scalar, hz z]
  | ι x => rw [onCl_vector, onCl_vector, onCl_vector, onCl_vector, he]
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem onCl_smul (z : ℂ) (x : Cl m) : s.onCl (z • x) = s.scalar z • s.onCl x := by
  rw [Algebra.smul_def, map_mul, onCl_scalar, Algebra.smul_def]

theorem onCl_gen (i : Index m) : s.onCl (gen i) = gen (s.perm i) := by
  rw [gen, onCl_vector, gen]
  congr 1
  funext j
  have he : s.perm j = i ↔ j = s.perm i := by
    nth_rw 1 [← s.perm_inv i]
    exact s.perm.injective.eq_iff
  simp [onSpace, Pi.single_apply, he, apply_ite s.scalar]

theorem onCl_blade (i j : Index m) : s.onCl (blade i j) = blade (s.perm i) (s.perm j) := by
  rw [blade, map_mul, onCl_gen, onCl_gen, s.swap, blade]

end Symmetry
end Langlands.Endoscopy.Real.EllipticClifford
