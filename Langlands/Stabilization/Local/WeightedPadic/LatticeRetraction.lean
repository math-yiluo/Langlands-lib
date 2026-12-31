import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Projection

/-! # Determinants of blocks in a split lattice -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.WeightedPadic

variable {R : Type*} [CommRing R] (F : Type*) [Field F]
  {E : Type*} [AddCommGroup E] [Module R E] [Module F E]

/-- A retraction of the ambient space onto a summand whose associated projection
preserves the given submodule. -/
structure LatticeRetraction (L : Submodule R E) (V : Type*) [AddCommGroup V] [Module F V] where
  incl : V →ₗ[F] E
  proj : E →ₗ[F] V
  left : Function.LeftInverse proj incl
  preserves : ∀ x ∈ L, incl (proj x) ∈ L

namespace LatticeRetraction

variable {F} {L : Submodule R E} {V : Type*} [AddCommGroup V] [Module F V]
  (P : LatticeRetraction F L V)

/-- The diagonal block on the summand. -/
def block (T : Module.End F E) : Module.End F V := P.proj.comp (T.comp P.incl)

theorem block_apply (T : Module.End F E) (x : V) :
    P.block T x = P.proj (T (P.incl x)) := rfl

private theorem det_unipotent [FiniteDimensional F V] (T : Module.End F V)
    (h : IsNilpotent (T - 1)) : LinearMap.det T = 1 := by
  have hn : IsNilpotent (1 - T) := by simpa using h.neg
  have he := LinearMap.eval_charpoly (1 - T) 1
  rw [hn.charpoly_eq_X_pow_finrank, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    map_one, sub_sub_cancel] at he
  exact he.symm

private theorem left_det [FiniteDimensional F V] (T : Module.End F E)
    (hn : IsNilpotent (T - 1)) (ht : ∀ x, P.proj x = 0 → P.proj (T x) = 0) :
    LinearMap.det (P.block T) = 1 := by
  apply det_unipotent
  have h (x : E) : P.proj ((T - 1) x) = (P.block T - 1) (P.proj x) := by
    have h₀ := ht (x - P.incl (P.proj x)) (by rw [map_sub, P.left, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at h₀
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, h₀, block_apply]
  have hp (n : ℕ) (x : E) :
      P.proj (((T - 1) ^ n) x) = ((P.block T - 1) ^ n) (P.proj x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, h, ih, Module.End.mul_apply]
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, LinearMap.ext fun x => ?_⟩
  simpa only [P.left x, hn, LinearMap.zero_apply, map_zero] using (hp n (P.incl x)).symm

private theorem right_det [FiniteDimensional F V] (T : Module.End F E)
    (hn : IsNilpotent (T - 1)) (ht : ∀ x, T (P.incl x) ∈ LinearMap.range P.incl) :
    LinearMap.det (P.block T) = 1 := by
  apply det_unipotent
  have h (x : V) : (T - 1) (P.incl x) = P.incl ((P.block T - 1) x) := by
    obtain ⟨y, hy⟩ := ht x
    simp only [LinearMap.sub_apply, Module.End.one_apply, block_apply, map_sub, ← hy, P.left y]
  have hp (n : ℕ) (x : V) :
      ((T - 1) ^ n) (P.incl x) = P.incl (((P.block T - 1) ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, h, Module.End.mul_apply]
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, LinearMap.ext fun x => P.left.injective ?_⟩
  rw [← hp, hn, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

variable [Algebra R F] [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R F]

private theorem det_of_preserves [Module R V] [IsScalarTower R F V]
    (N : Submodule R V) [Submodule.IsLattice F N]
    (T : Module.End F V) (ht : ∀ x ∈ N, T x ∈ N) :
    ∃ r : R, algebraMap R F r = LinearMap.det T := by
  let b := Module.Free.chooseBasis R N
  let c := b.extendOfIsLattice F
  let t := (T.restrictScalars R).restrict (p := N) (fun {x} hx => ht x hx)
  refine ⟨(LinearMap.toMatrix b b t).det, ?_⟩
  rw [RingHom.map_det, ← LinearMap.det_toMatrix c T]
  congr 1
  ext i j
  have h (x : N) : c.repr x.val i = algebraMap R F (b.repr x i) := by
    have hx : (∑ k, algebraMap R F (b.repr x k) • c k) = x.val := by
      simpa only [c, Module.Basis.extendOfIsLattice_apply, algebraMap_smul,
        Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val (b.sum_repr x)
    conv_lhs => rw [← hx, c.repr_sum_self]
  rw [LinearMap.toMatrix_apply]
  change algebraMap R F (LinearMap.toMatrix b b t i j) = _
  rw [LinearMap.toMatrix_apply]
  rw [← h, show c j = (b j).val from Module.Basis.extendOfIsLattice_apply F b j]
  rfl

variable [IsScalarTower R F E]

theorem block_det [Submodule.IsLattice F L] (T : Module.End F E) (ht : ∀ x ∈ L, T x ∈ L) :
    ∃ r : R, algebraMap R F r = LinearMap.det (P.block T) := by
  let : Module R V := Module.compHom V (algebraMap R F)
  have : IsScalarTower R F V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let N := L.map (P.proj.restrictScalars R)
  have : Submodule.IsLattice F N := {
    fg := Submodule.FG.map _ (Submodule.IsLattice.fg (A := F) (M := L))
    span_eq_top := by
      change Submodule.span F (P.proj '' (L : Set E)) = ⊤
      rw [← Submodule.map_span, Submodule.IsLattice.span_eq_top (A := F) (M := L),
        Submodule.map_top, LinearMap.range_eq_top]
      exact Function.RightInverse.surjective P.left }
  apply det_of_preserves N
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ht _ (P.preserves x hx), rfl⟩

/-- A lattice-preserving product `A * B * C` bounds the determinant on a summand.
The left unipotent preserves the complementary subspace. The middle factor
and the right unipotent preserve the summand. -/
theorem factor_det [FiniteDimensional F V] [Submodule.IsLattice F L]
    (A B C : Module.End F E) (b : Module.End F V)
    (hA : IsNilpotent (A - 1)) (ha : ∀ x, P.proj x = 0 → P.proj (A x) = 0)
    (hb : ∀ x, B (P.incl x) = P.incl (b x))
    (hC : IsNilpotent (C - 1)) (hc : ∀ x, C (P.incl x) ∈ LinearMap.range P.incl)
    (ht : ∀ x ∈ L, A (B (C x)) ∈ L) : ∃ r : R, algebraMap R F r = LinearMap.det b := by
  have he : P.block (A * B * C) = P.block A * b * P.block C := by
    ext x
    obtain ⟨y, hy⟩ := hc x
    simp only [block_apply, Module.End.mul_apply, ← hy, P.left y, hb]
  have h := P.block_det (A * B * C) ht
  rwa [he, map_mul, map_mul, P.left_det A hA ha, P.right_det C hC hc, one_mul, mul_one] at h

/-- In coordinates given by an injective map and a complementary subspace, the
splitting of the lattice suffices for the block determinant argument. -/
theorem det_of_split (L : Submodule R E) [Submodule.IsLattice F L] [FiniteDimensional F V]
    (i : V →ₗ[F] E) (hi : Function.Injective i) (W : Submodule F E)
    (hW : IsCompl (LinearMap.range i) W)
    (hs : ∀ x ∈ L, ∃ y ∈ L, ∃ z ∈ L, x = y + z ∧ y ∈ LinearMap.range i ∧ z ∈ W)
    (A B C : Module.End F E) (b : Module.End F V)
    (hA : IsNilpotent (A - 1)) (ha : ∀ x ∈ W, A x ∈ W)
    (hb : ∀ x, B (i x) = i (b x))
    (hC : IsNilpotent (C - 1)) (hc : ∀ x, C (i x) ∈ LinearMap.range i)
    (ht : ∀ x ∈ L, A (B (C x)) ∈ L) : ∃ r : R, algebraMap R F r = LinearMap.det b := by
  let e := LinearEquiv.ofInjective i hi
  let p := e.symm.toLinearMap.comp ((LinearMap.range i).projectionOnto W hW)
  have hp (x : V) : p (i x) = x := by
    change e.symm ((LinearMap.range i).projectionOnto W hW (e x)) = x
    rw [Submodule.projectionOnto_apply_left, e.symm_apply_apply]
  have hz (x : E) : p x = 0 ↔ x ∈ W := by
    change e.symm (_ : LinearMap.range i) = 0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective, Submodule.projectionOnto_apply_eq_zero_iff]
  let P : LatticeRetraction F L V := {
    incl := i
    proj := p
    left := hp
    preserves := by
      intro x hx
      obtain ⟨y, hy, z, _, rfl, ⟨u, rfl⟩, hz'⟩ := hs x hx
      rw [map_add, hp, (hz _).mpr hz', add_zero]
      exact hy }
  exact P.factor_det A B C b hA (fun x hx => (hz _).mpr (ha x ((hz _).mp hx))) hb hC hc ht

#check LatticeRetraction
#check det_of_split

end LatticeRetraction
end Langlands.Stabilization.Local.WeightedPadic
