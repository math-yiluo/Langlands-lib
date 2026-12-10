import Mathlib.Algebra.Polynomial.AlgebraMap
import Langlands.LinearAlgebra.TensorPowerTraceIsolation
import Langlands.Representation.Hecke.LevelHeckeCompression
import Langlands.Representation.Hecke.ProductLevelTensor
import Langlands.Shimura.LevelHeckeBasis

/-! # Support of tensors of positive Hecke powers -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

section Algebra

variable {R A B C : Type*} [CommRing R] [Ring A] [Ring B] [Ring C]
variable [Algebra R A] [Algebra R B] [Algebra R C]

/-- The span of the images of positive powers in the first factor tensored with any
element of the second factor. -/
def positivePowerTensorSpan (φ : A ⊗[R] B →ₐ[R] C) (a : A) : Submodule R C :=
  Submodule.span R {x | ∃ (m : ℕ) (_ : 0 < m) (b : B), x = φ ((a ^ m) ⊗ₜ[R] b)}

theorem mem_positivePowerTensorSpan (φ : A ⊗[R] B →ₐ[R] C) (a : A)
    {m : ℕ} (hm : 0 < m) (b : B) : φ ((a ^ m) ⊗ₜ[R] b) ∈ positivePowerTensorSpan φ a :=
  Submodule.subset_span ⟨m, hm, b, rfl⟩

theorem mul_mem_positivePowerTensorSpan (φ : A ⊗[R] B →ₐ[R] C) (a : A) {x y : C}
    (hx : x ∈ positivePowerTensorSpan φ a) (hy : y ∈ positivePowerTensorSpan φ a) :
    x * y ∈ positivePowerTensorSpan φ a := by
  unfold positivePowerTensorSpan at hx hy ⊢
  induction hx using Submodule.span_induction generalizing y with
  | mem x hx =>
    obtain ⟨m, hm, b, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, hn, d, rfl⟩ := hy
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ← pow_add]
      exact mem_positivePowerTensorSpan φ a (Nat.add_pos_left hm _) _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul _ _ _ ih => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ (ih₁ hy) (ih₂ hy)
  | smul _ _ _ ih => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ _ (ih hy)

/-- Every positive power of an element of this span remains in the span. -/
theorem pow_mem_positivePowerTensorSpan (φ : A ⊗[R] B →ₐ[R] C) (a : A) {x : C}
    (hx : x ∈ positivePowerTensorSpan φ a) {m : ℕ} (hm : 0 < m) :
    x ^ m ∈ positivePowerTensorSpan φ a := by
  have h (r : ℕ) : x ^ (r + 1) ∈ positivePowerTensorSpan φ a := by
    induction r with
    | zero => simpa only [zero_add, pow_one] using hx
    | succ r ih =>
      rw [pow_succ x (r + 1)]
      exact mul_mem_positivePowerTensorSpan φ a ih hx
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [Nat.add_comm 1 r] using h r

end Algebra

section Trace

open Langlands.LinearAlgebra Langlands.PositiveTraceForms
open scoped Polynomial

universe v w

variable {A C : Type*} {B : Type v} [Ring A] [Ring B] [Ring C]
  [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C]
variable {V M : Type w} [AddCommGroup V] [Module ℂ V] [Module C V]
  [IsScalarTower ℂ C V] [FiniteDimensional ℂ V]
  [AddCommGroup M] [Module ℂ M] [Module C M] [IsScalarTower ℂ C M] [FiniteDimensional ℂ M]

/-- Trace isolation by an element of the positive tensor span. The first algebra
can be noncommutative since only the powers of its specified element are used. -/
theorem exists_traceProjector_positivePowerTensorSpan
    (hchar : SimpleTensorModuleCharacterStatement.{0, 0, v, w})
    (φ : A ⊗[ℂ] B →ₐ[ℂ] C) (a : A) (j : V →ₗ[C] M) (hj : Function.Injective j)
    (hn : ¬ IsNilpotent (act V (φ (a ⊗ₜ[ℂ] (1 : B))))) :
    ∃ (x : C) (d : ℕ), x ∈ positivePowerTensorSpan φ a ∧ 0 < d ∧
      ∀ (b : B) (l : ℂ), (∀ u : V, φ (1 ⊗ₜ[ℂ] b) • u = l • u) →
        ∀ m : ℕ, 0 < m →
          LinearMap.trace ℂ M (act M (x ^ m * φ (1 ⊗ₜ[ℂ] b))) = (d : ℂ) * l := by
  let ψ : ℂ[X] ⊗[ℂ] B →ₐ[ℂ] C :=
    φ.comp (Algebra.TensorProduct.map (Polynomial.aeval a) (AlgHom.id ℂ B))
  have hψ (p : ℂ[X]) (b : B) : ψ (p ⊗ₜ[ℂ] b) = φ (Polynomial.aeval a p ⊗ₜ[ℂ] b) := by
    change φ (Algebra.TensorProduct.map (Polynomial.aeval a) (AlgHom.id ℂ B) (p ⊗ₜ[ℂ] b)) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  let : Module (ℂ[X] ⊗[ℂ] B) V := Module.compHom V ψ.toRingHom
  let : Module (ℂ[X] ⊗[ℂ] B) M := Module.compHom M ψ.toRingHom
  have : IsScalarTower ℂ (ℂ[X] ⊗[ℂ] B) V := by
    refine IsScalarTower.of_algebraMap_smul (A := ℂ[X] ⊗[ℂ] B) fun (l : ℂ) (u : V) => ?_
    change ψ (algebraMap ℂ (ℂ[X] ⊗[ℂ] B) l) • u = _
    rw [AlgHom.commutes, algebraMap_smul]
  have : IsScalarTower ℂ (ℂ[X] ⊗[ℂ] B) M := by
    refine IsScalarTower.of_algebraMap_smul (A := ℂ[X] ⊗[ℂ] B) fun (l : ℂ) (u : M) => ?_
    change ψ (algebraMap ℂ (ℂ[X] ⊗[ℂ] B) l) • u = _
    rw [AlgHom.commutes, algebraMap_smul]
  let j' : V →ₗ[ℂ[X] ⊗[ℂ] B] M :=
    { toFun := j
      map_add' := j.map_add
      map_smul' := fun t u => j.map_smul (ψ t) u }
  let t : ℂ[X] ⊗[ℂ] B := Polynomial.X ⊗ₜ[ℂ] (1 : B)
  have hn' : ¬ IsNilpotent (act V t) := by
    have heq : act V t = act V (φ (a ⊗ₜ[ℂ] (1 : B))) := by
      ext u
      change ψ (Polynomial.X ⊗ₜ[ℂ] (1 : B)) • u = _
      rw [hψ, Polynomial.aeval_X]
      rfl
    rwa [heq]
  obtain ⟨z, d, hd, hproj⟩ :=
    exists_traceProjector_tensor hchar j' hj (Polynomial.X : ℂ[X]) hn'
  refine ⟨ψ (t * z), d, ?_, hd, fun b l hb m hm => ?_⟩
  · clear hproj
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      rw [mul_add, map_add]
      exact Submodule.add_mem _ h₁ h₂
    | tmul p b =>
      change ψ ((Polynomial.X ⊗ₜ[ℂ] (1 : B)) * (p ⊗ₜ[ℂ] b)) ∈ _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hψ, map_mul, Polynomial.aeval_X]
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, mul_add, TensorProduct.add_tmul, map_add]
        exact Submodule.add_mem _ hp hq
      | monomial n c =>
        rw [Polynomial.aeval_monomial, ← Algebra.smul_def, Algebra.mul_smul_comm,
          ← pow_succ', ← TensorProduct.smul_tmul', map_smul]
        exact Submodule.smul_mem _ _ (mem_positivePowerTensorSpan φ a (Nat.succ_pos n) b)
  · have htest : ψ (1 ⊗ₜ[ℂ] b) = φ (1 ⊗ₜ[ℂ] b) := by
      rw [hψ, map_one]
    have hb' (u : V) : (1 ⊗ₜ[ℂ] b : ℂ[X] ⊗[ℂ] B) • u = l • u := by
      change ψ (1 ⊗ₜ[ℂ] b) • u = l • u
      rw [htest, hb]
    have hact (q : ℂ[X] ⊗[ℂ] B) : act M q = act M (ψ q) := by
      ext u
      rfl
    have htrace := hproj (1 ⊗ₜ[ℂ] b) l hb' m hm
    change LinearMap.trace ℂ M (act M ((t * z) ^ m * (1 ⊗ₜ[ℂ] b))) = _ at htrace
    rwa [hact, map_mul, map_pow, htest] at htrace

end Trace

section Hecke

open Langlands.Jacquet

variable {G H J : Type*}
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
variable (P : CompactOpenLevel J) (K : CompactOpenLevel G) (L : CompactOpenLevel H)
variable (e : J ≃* G × H) (hP : P.subgroup.map e.toMonoidHom = K.subgroup.prod L.subgroup)

local notation "φ" => productTensorHomOfEquiv K.subgroup L.subgroup ℂ e hP

/-- With Iwahori contraction in the first factor, the span of the transported tensors
has a finite double-coset expansion using only representatives whose first coordinate
is a positive power of the contracting element. -/
theorem exists_doubleCoset_sum_of_mem_positivePowerTensorSpan
    {N M Nbar : Subgroup G} {g : G}
    (hg : IsIwahoriContraction K.openSubgroup N M Nbar g)
    {x : LevelHeckeAlgebra ℂ P.subgroup}
    (hx : x ∈ positivePowerTensorSpan φ (normalizedDoubleCoset K g)) :
    ∃ (s : Finset J) (c : J → ℂ), (∀ j ∈ s, ∃ m : ℕ, 0 < m ∧ (e j).1 = g ^ m) ∧
      (∑ j ∈ s, c j • (doubleCoset P j : LevelHeckeAlgebra ℂ P.subgroup)) = x := by
  let T : Set J := {j | ∃ m : ℕ, 0 < m ∧ (e j).1 = g ^ m}
  let S := Submodule.span ℂ ((doubleCoset P : J → LevelHeckeAlgebra ℂ P.subgroup) '' T)
  have hs : positivePowerTensorSpan φ (normalizedDoubleCoset K g) ≤ S := by
    unfold positivePowerTensorSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, b, rfl⟩
    rw [normalizedDoubleCoset_pow_of_iwahori K hg hm]
    let d := (Fintype.card (HeckeCosets K K (g ^ m)) : ℂ)⁻¹
    change φ ((d • (doubleCoset K (g ^ m) : LevelHeckeAlgebra ℂ K.subgroup)) ⊗ₜ[ℂ] b) ∈ S
    rw [← TensorProduct.smul_tmul', map_smul]
    apply Submodule.smul_mem
    have hb : b ∈ Submodule.span ℂ
        (Set.range (doubleCoset L : H → LevelHeckeAlgebra ℂ L.subgroup)) := by
      rw [span_doubleCoset ℂ L]
      exact Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨h, rfl⟩ := ha
      rw [productTensorHomOfEquiv_doubleCoset ℂ P K L e hP]
      exact Submodule.subset_span ⟨e.symm (g ^ m, h), ⟨m, hm, by simp⟩, rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem S ha hb
    | smul t a _ ha =>
      rw [TensorProduct.tmul_smul, map_smul]
      exact Submodule.smul_mem S t ha
  obtain ⟨c, hc, heq⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp (hs hx)
  refine ⟨c.support, c, fun j hj => (Finsupp.mem_supported ℂ c).mp hc hj, ?_⟩
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using heq

/-- A Hecke element supported on the level in the first factor is the tensor
of the first Hecke unit and an element of the second factor. -/
theorem exists_one_tmul_of_support (x : LevelHeckeAlgebra ℂ P.subgroup)
    (hx : ∀ g : J, x.1 (g : J ⧸ P.subgroup) ≠ 0 → (e g).1 ∈ K.subgroup) :
    ∃ b : LevelHeckeAlgebra ℂ L.subgroup, φ (1 ⊗ₜ[ℂ] b) = x := by
  classical
  let B := heckeAlgebraBasis ℂ P
  let c := B.repr x
  let F := (φ).comp (Algebra.TensorProduct.includeRight :
    LevelHeckeAlgebra ℂ L.subgroup →ₐ[ℂ]
      LevelHeckeAlgebra ℂ K.subgroup ⊗[ℂ] LevelHeckeAlgebra ℂ L.subgroup)
  refine ⟨∑ q ∈ c.support, c q • doubleCoset L (e (Quotient.out q)).2, ?_⟩
  change F _ = x
  conv_rhs => rw [← B.linearCombination_repr x]
  rw [map_sum, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [map_smul]
  congr 1
  let g : J := Quotient.out q
  have hq' : DoubleCoset.mk P.subgroup P.subgroup g = q := DoubleCoset.out_eq' q
  have hval : c q = x.1 (g : J ⧸ P.subgroup) := by
    change B.repr x q = _
    rw [← hq']
    exact heckeBasis_repr_mk ℂ P P x g
  have hg : (e g).1 ∈ K.subgroup := hx g (hval ▸ Finsupp.mem_support_iff.mp hq)
  have hunit : (doubleCoset K (e g).1 : LevelHeckeAlgebra ℂ K.subgroup) = 1 := by
    rw [← doubleCoset_one K]
    exact doubleCoset_eq_of_mk_eq ℂ K (DoubleCoset.eq.mpr
      ⟨(e g).1⁻¹, K.subgroup.inv_mem hg, 1, K.subgroup.one_mem, by simp⟩)
  change φ (1 ⊗ₜ[ℂ] doubleCoset L (e g).2) = B q
  rw [← hunit, productTensorHomOfEquiv_doubleCoset ℂ P K L e hP]
  change doubleCoset P (e.symm (e g)) = B q
  rw [e.symm_apply_apply, ← hq']
  exact (heckeAlgebraBasis_mk ℂ P g).symm

end Hecke

end Langlands.Shimura.LevelHecke
