import Langlands.Algebra.OrderedPBWBasis
import Langlands.Algebra.HarishChandra.VermaProjection
import Langlands.Representation.Archimedean.EnvelopingInduction

/-!
# A right derivative on `U(𝔤)` along an abelian complement

Let `𝔤 = 𝔮 ⊕ 𝔞` be a finite-dimensional complex Lie algebra, with `𝔮` a Lie subalgebra and `𝔞` an
abelian subspace. This file constructs linear maps `D : U(𝔤) → U(𝔤) ⊗ 𝔞` and
`S_q : U(𝔤) → U(𝔤)` (`q ∈ ℕ`) with `D(1) = 0`, `D(a x) = a D(x)`, `D(x y) = D(x) y + x ⊗ y`,
`S_q(1) = q⁻¹` (so `S_0(1) = 0`), `S_q(a x) = a S_q(x)` and `S_q(x y) = S_{q+1}(x) y` for
`a ∈ 𝔮`, `y ∈ 𝔞`. With `mulMap : U(𝔤) ⊗ 𝔞 → U(𝔤)`, `x ⊗ y ↦ x y`, it derives the Euler identity
`mulMap(D(S_q x)) + q S_q(x) = x` for `q ≥ 1` (`RightDerivativeData.euler`), its degree-zero form
`mulMap(D(S_0 x)) = x` for `x` in the left ideal `U(𝔤) 𝔞` (`RightDerivativeData.euler_zero`), and
the equivariance of `D` and `S_q`. See `EnvelopingRightDerivative.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra.EnvelopingRightDerivative

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

theorem ι_lie (x y : L) : ι ⁅x, y⁆ = ι x * ι y - ι y * ι x := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]

section Spanning

variable (Q : LieSubalgebra ℂ L) (A : Submodule ℂ L)

/-- The span of the products `ι(a₁) ⋯ ι(a_r) ι(y₁) ⋯ ι(y_s)` with `aᵢ ∈ 𝔮`, `yⱼ ∈ 𝔞`. -/
def wordSpan : Submodule ℂ U :=
  Submodule.span ℂ {x | ∃ (as : List Q) (ys : List A),
    x = (as.map (fun a : Q => ι (a : L))).prod * (ys.map (fun y : A => ι (y : L))).prod}

variable {Q A}

theorem word_mem_wordSpan (as : List Q) (ys : List A) :
    (as.map (fun a : Q => ι (a : L))).prod * (ys.map (fun y : A => ι (y : L))).prod ∈ wordSpan Q A :=
  Submodule.subset_span ⟨as, ys, rfl⟩

theorem one_mem_wordSpan : (1 : U) ∈ wordSpan Q A := by
  simpa using word_mem_wordSpan (Q := Q) (A := A) [] []

theorem ι_mul_mem_wordSpan_of_mem_left {a : L} (ha : a ∈ Q) {x : U} (hx : x ∈ wordSpan Q A) :
    ι a * x ∈ wordSpan Q A := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨as, ys, rfl⟩ := hx
    have h := word_mem_wordSpan (⟨a, ha⟩ :: as) ys
    simpa only [List.map_cons, List.prod_cons, mul_assoc] using h
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

variable (hQA : Q.toSubmodule ⊔ A = ⊤)
include hQA

theorem ι_mul_word_mem_wordSpan (as : List Q) :
    ∀ y ∈ A, ∀ ys : List A,
      ι y * ((as.map (fun a : Q => ι (a : L))).prod * (ys.map (fun y : A => ι (y : L))).prod) ∈
        wordSpan Q A := by
  induction as with
  | nil =>
    intro y hy ys
    have h := word_mem_wordSpan (Q := Q) [] (⟨y, hy⟩ :: ys)
    simpa only [List.map_nil, List.prod_nil, one_mul, List.map_cons, List.prod_cons] using h
  | cons a as ih =>
    intro y hy ys
    have hmem : ⁅y, (a : L)⁆ ∈ Q.toSubmodule ⊔ A := hQA ▸ Submodule.mem_top
    obtain ⟨q', hq', y', hy', hsum⟩ := Submodule.mem_sup.1 hmem
    have hcomm : ι y * ι (a : L) = ι (a : L) * ι y + ι q' + ι y' := by
      rw [add_assoc, ← map_add, hsum, ι_lie]; abel
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, ← mul_assoc, hcomm]
    simp only [add_mul, mul_assoc]
    refine add_mem (add_mem ?_ ?_) (ih y' hy' ys)
    · exact ι_mul_mem_wordSpan_of_mem_left a.2 (ih y hy ys)
    · exact ι_mul_mem_wordSpan_of_mem_left hq' (word_mem_wordSpan as ys)

theorem ι_mul_mem_wordSpan {y : L} (hy : y ∈ A) {x : U} (hx : x ∈ wordSpan Q A) :
    ι y * x ∈ wordSpan Q A := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨as, ys, rfl⟩ := hx
    exact ι_mul_word_mem_wordSpan hQA as y hy ys
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

theorem wordSpan_eq_top : wordSpan Q A = ⊤ := by
  have key : ∀ t : U, ∀ x ∈ wordSpan Q A, t * x ∈ wordSpan Q A := by
    intro t
    refine Langlands.Archimedean.InfinitesimalCharacter.envInduction
      (C := fun t => ∀ x ∈ wordSpan Q A, t * x ∈ wordSpan Q A) ?_ ?_ ?_ ?_ t
    · intro r x hx
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ r hx
    · intro z x hx
      have hmem : z ∈ Q.toSubmodule ⊔ A := hQA ▸ Submodule.mem_top
      obtain ⟨q', hq', y', hy', rfl⟩ := Submodule.mem_sup.1 hmem
      rw [map_add, add_mul]
      exact add_mem (ι_mul_mem_wordSpan_of_mem_left hq' hx) (ι_mul_mem_wordSpan hQA hy' hx)
    · intro a b ha hb x hx
      rw [mul_assoc]
      exact ha _ (hb x hx)
    · intro a b ha hb x hx
      rw [add_mul]
      exact add_mem (ha x hx) (hb x hx)
  refine eq_top_iff.2 fun t _ => ?_
  simpa using key t 1 one_mem_wordSpan

/-- **Spanning.** A subspace of `U(𝔤)` containing `1`, stable under left multiplication by `𝔮`
and under right multiplication by `𝔞`, is all of `U(𝔤)`. -/
theorem eq_top_of_one_mem (M : Submodule ℂ U) (h1 : (1 : U) ∈ M)
    (hl : ∀ a ∈ Q, ∀ x ∈ M, ι a * x ∈ M) (hr : ∀ y ∈ A, ∀ x ∈ M, x * ι y ∈ M) : M = ⊤ := by
  refine eq_top_iff.2 ((wordSpan_eq_top hQA).symm.le.trans ?_)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨as, ys, rfl⟩
  have hys : (ys.map (fun y : A => ι (y : L))).prod ∈ M := by
    induction ys using List.reverseRecOn with
    | nil => simpa using h1
    | append_singleton l y ih =>
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      exact hr y y.2 _ ih
  induction as with
  | nil => simpa using hys
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact hl a a.2 _ ih

/-- Induction principle from the spanning theorem. -/
theorem induction_on {C : U → Prop} (zero : C 0) (add : ∀ x y, C x → C y → C (x + y))
    (smul : ∀ (c : ℂ) x, C x → C (c • x)) (one : C 1)
    (left : ∀ a ∈ Q, ∀ x, C x → C (ι a * x)) (right : ∀ y ∈ A, ∀ x, C x → C (x * ι y))
    (x : U) : C x := by
  let M : Submodule ℂ U :=
    { carrier := {x | C x}
      add_mem' := fun {x y} => add x y
      zero_mem' := zero
      smul_mem' := smul }
  have h := eq_top_of_one_mem hQA M one left right
  have hx : x ∈ M := h ▸ Submodule.mem_top
  exact hx

end Spanning

section Data

variable (Q : LieSubalgebra ℂ L) (A : Submodule ℂ L)

/-- Multiplication `U(𝔤) ⊗ 𝔞 → U(𝔤)`, `x ⊗ y ↦ x y`. -/
def mulMap : U ⊗[ℂ] A →ₗ[ℂ] U :=
  TensorProduct.lift ((LinearMap.mul ℂ U).compl₂
    ((UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U).toLinearMap ∘ₗ A.subtype))

@[simp]
theorem mulMap_tmul (x : U) (y : A) : mulMap A (x ⊗ₜ y) = x * ι (y : L) := by
  simp [mulMap]

/-- **Right derivative data** for `𝔤 = 𝔮 ⊕ 𝔞`: a linear map `D : U(𝔤) → U(𝔤) ⊗ 𝔞` and linear
maps `S_q : U(𝔤) → U(𝔤)` with `D(1) = 0`, `D(a x) = a D(x)`, `D(x y) = D(x) y + x ⊗ y`,
`S_q(1) = q⁻¹`, `S_q(a x) = a S_q(x)` and `S_q(x y) = S_{q+1}(x) y`, for `a ∈ 𝔮` and `y ∈ 𝔞`. -/
structure RightDerivativeData where
  /-- The right derivative `D`. -/
  D : U →ₗ[ℂ] U ⊗[ℂ] A
  /-- The rescalings `S_q`. -/
  S : ℕ → U →ₗ[ℂ] U
  D_one : D 1 = 0
  D_left : ∀ a ∈ Q, ∀ x : U, D (ι a * x) = (LinearMap.mulLeft ℂ (ι a)).rTensor A (D x)
  D_right : ∀ (y : A) (x : U),
    D (x * ι (y : L)) = (LinearMap.mulRight ℂ (ι (y : L))).rTensor A (D x) + x ⊗ₜ y
  S_one : ∀ q : ℕ, S q 1 = (q : ℂ)⁻¹ • 1
  S_left : ∀ (q : ℕ), ∀ a ∈ Q, ∀ x : U, S q (ι a * x) = ι a * S q x
  S_right : ∀ (q : ℕ) (y : A) (x : U), S q (x * ι (y : L)) = S (q + 1) x * ι (y : L)

end Data

section Construction

open Langlands.Algebra.UniversalEnveloping

variable [FiniteDimensional ℂ L] (Q : LieSubalgebra ℂ L) (A : Submodule ℂ L)

/-- The ordered monomials of `𝔮` in a fixed basis, in `U(𝔤)`. -/
def monoQ (f : Fin (Module.finrank ℂ Q) → ℕ) : U :=
  (List.ofFn fun i => ι ((Module.finBasis ℂ Q i : Q) : L) ^ f i).prod

/-- The ordered monomials of `𝔞` in a fixed basis, in `U(𝔤)`. -/
def monoA (g : Fin (Module.finrank ℂ A) → ℕ) : U :=
  (List.ofFn fun j => ι ((Module.finBasis ℂ A j : A) : L) ^ g j).prod

variable {Q A}

/-- The basis of `𝔤` made of the basis of `𝔮` followed by the basis of `𝔞`. -/
def adaptedBasis (hQA : IsCompl Q.toSubmodule A) :
    Module.Basis (Fin (Module.finrank ℂ Q + Module.finrank ℂ A)) ℂ L :=
  (((Module.finBasis ℂ Q).prod (Module.finBasis ℂ A)).map
    (Submodule.prodEquivOfIsCompl Q.toSubmodule A hQA)).reindex finSumFinEquiv

theorem adaptedBasis_castAdd (hQA : IsCompl Q.toSubmodule A)
    (i : Fin (Module.finrank ℂ Q)) :
    adaptedBasis hQA (Fin.castAdd _ i) = ((Module.finBasis ℂ Q i : Q) : L) := by
  simp only [adaptedBasis, Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd,
    Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl]
  exact add_zero _

theorem adaptedBasis_natAdd (hQA : IsCompl Q.toSubmodule A)
    (j : Fin (Module.finrank ℂ A)) :
    adaptedBasis hQA (Fin.natAdd _ j) = ((Module.finBasis ℂ A j : A) : L) := by
  simp only [adaptedBasis, Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd,
    Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr]
  exact zero_add _

/-- The ordered PBW basis of `U(𝔤)` for `adaptedBasis`. -/
def pbwBasis (hQA : IsCompl Q.toSubmodule A) :
    Module.Basis (Fin (Module.finrank ℂ Q + Module.finrank ℂ A) → ℕ) ℂ U :=
  Module.Basis.mk (orderedPBWBasis.{0, u} ℂ L _ (adaptedBasis hQA)).1
    (orderedPBWBasis.{0, u} ℂ L _ (adaptedBasis hQA)).2.ge

theorem pbwBasis_apply (hQA : IsCompl Q.toSubmodule A)
    (e : Fin (Module.finrank ℂ Q + Module.finrank ℂ A) → ℕ) :
    pbwBasis hQA e =
      monoQ Q (fun i => e (Fin.castAdd _ i)) * monoA A (fun j => e (Fin.natAdd _ j)) := by
  rw [pbwBasis, Module.Basis.mk_apply, orderedPBWMonomial, List.ofFn_add, List.prod_append]
  simp only [monoQ, monoA]
  congr 2
  · congr 1
    funext i
    exact congrArg (fun t => ι t ^ e (Fin.castAdd _ i)) (adaptedBasis_castAdd hQA i)
  · congr 1
    funext j
    rw [adaptedBasis_natAdd]

theorem pbwBasis_append (hQA : IsCompl Q.toSubmodule A) (f : Fin (Module.finrank ℂ Q) → ℕ)
    (g : Fin (Module.finrank ℂ A) → ℕ) :
    pbwBasis hQA (Fin.append f g) = monoQ Q f * monoA A g := by
  rw [pbwBasis_apply]
  simp only [Fin.append_left, Fin.append_right]

variable (Q) in
/-- The span of the `𝔮`-monomials, which is the image of `U(𝔮)` in `U(𝔤)`. -/
def qSpan : Submodule ℂ U :=
  Submodule.span ℂ (Set.range (monoQ Q))

variable (Q) in
/-- The algebra map `U(𝔮) → U(𝔤)`. -/
def qHom : UniversalEnvelopingAlgebra ℂ Q →ₐ[ℂ] U :=
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U).comp Q.incl)

theorem qSpan_eq_range : qSpan Q = LinearMap.range (qHom Q).toLinearMap := by
  have h := (orderedPBWBasis.{0, u} ℂ Q _ (Module.finBasis ℂ Q)).2
  rw [LinearMap.range_eq_map, ← h, Submodule.map_span, ← Set.range_comp, qSpan]
  congr 2
  funext f
  simp [qHom, orderedPBWMonomial, monoQ, map_list_prod, List.map_ofFn, Function.comp_def]

theorem monoQ_mem_qSpan (f : Fin (Module.finrank ℂ Q) → ℕ) : monoQ Q f ∈ qSpan Q :=
  Submodule.subset_span ⟨f, rfl⟩

theorem one_mem_qSpan : (1 : U) ∈ qSpan Q := by
  have h := monoQ_mem_qSpan (Q := Q) 0
  simpa [monoQ] using h

theorem ι_mul_mem_qSpan {a : L} (ha : a ∈ Q) {x : U} (hx : x ∈ qSpan Q) : ι a * x ∈ qSpan Q := by
  rw [qSpan_eq_range] at hx ⊢
  obtain ⟨x', rfl⟩ := hx
  refine ⟨UniversalEnvelopingAlgebra.ι ℂ (⟨a, ha⟩ : Q) * x', ?_⟩
  simp [qHom]

theorem monoA_zero : monoA A 0 = 1 := by
  simp [monoA]

theorem monoA_mul_ι (hA : ∀ y ∈ A, ∀ y' ∈ A, ⁅y, y'⁆ = 0) (g : Fin (Module.finrank ℂ A) → ℕ)
    (j : Fin (Module.finrank ℂ A)) :
    monoA A g * ι ((Module.finBasis ℂ A j : A) : L) = monoA A (g + Pi.single j 1) := by
  have hc : ∀ i i', Commute (ι ((Module.finBasis ℂ A i : A) : L))
      (ι ((Module.finBasis ℂ A i' : A) : L)) := fun i i' => by
    rw [Commute, SemiconjBy, ← sub_eq_zero, ← ι_lie, hA _ (Module.finBasis ℂ A i).2 _
      (Module.finBasis ℂ A i').2, map_zero]
  have hcomm : Commute (ι ((Module.finBasis ℂ A j : A) : L)) (monoA A g) := by
    refine Commute.list_prod_right _ _ fun y hy => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact (hc j i).pow_right _
  rw [← hcomm.eq, monoA, monoA]
  exact Langlands.Algebra.HarishChandra.mul_ofFn_prod_pow_single
    (fun i => ι ((Module.finBasis ℂ A i : A) : L)) g j fun i _ _ => (hc i j).eq

variable (hQA : IsCompl Q.toSubmodule A)

/-- The right derivative on the PBW basis:
`D(m_𝔮(f) m_𝔞(g)) = Σ_j g_j m_𝔮(f) m_𝔞(g − δ_j) ⊗ y_j`. -/
def derivConstr : U →ₗ[ℂ] U ⊗[ℂ] A :=
  (pbwBasis hQA).constr ℂ fun e =>
    ∑ j, (e (Fin.natAdd _ j) : ℂ) •
      ((monoQ Q (fun i => e (Fin.castAdd _ i)) *
        monoA A ((fun j' => e (Fin.natAdd _ j')) - Pi.single j 1)) ⊗ₜ[ℂ]
          Module.finBasis ℂ A j)

/-- The rescaling on the PBW basis: `S_q(m_𝔮(f) m_𝔞(g)) = (|g| + q)⁻¹ m_𝔮(f) m_𝔞(g)`. -/
def scaleConstr (q : ℕ) : U →ₗ[ℂ] U :=
  (pbwBasis hQA).constr ℂ fun e =>
    ((∑ j, (e (Fin.natAdd _ j) : ℂ)) + q)⁻¹ • pbwBasis hQA e

theorem derivConstr_mul_monoA {x : U} (hx : x ∈ qSpan Q) (g : Fin (Module.finrank ℂ A) → ℕ) :
    derivConstr hQA (x * monoA A g) =
      ∑ j, (g j : ℂ) • ((x * monoA A (g - Pi.single j 1)) ⊗ₜ[ℂ] Module.finBasis ℂ A j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    rw [← pbwBasis_append hQA, derivConstr, Module.Basis.constr_basis]
    simp only [Fin.append_left, Fin.append_right]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [add_mul, map_add, hx, hy, TensorProduct.add_tmul, smul_add, Finset.sum_add_distrib]
  | smul c x _ hx =>
    simp only [smul_mul_assoc, map_smul, hx, ← TensorProduct.smul_tmul', Finset.smul_sum,
      smul_comm c]

theorem scaleConstr_mul_monoA (q : ℕ) {x : U} (hx : x ∈ qSpan Q)
    (g : Fin (Module.finrank ℂ A) → ℕ) :
    scaleConstr hQA q (x * monoA A g) = ((∑ j, (g j : ℂ)) + q)⁻¹ • (x * monoA A g) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    rw [← pbwBasis_append hQA, scaleConstr, Module.Basis.constr_basis]
    simp only [Fin.append_right]
  | zero => simp
  | add x y _ _ hx hy => simp only [add_mul, map_add, hx, hy, smul_add]
  | smul c x _ hx => simp only [smul_mul_assoc, map_smul, hx, smul_comm c]

omit [FiniteDimensional ℂ L] in
/-- The coefficient identity behind `D(x y) = D(x) y + x ⊗ y`. -/
theorem coeff_shift {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : (Fin n → ℕ) → M) (g : Fin n → ℕ) (j k : Fin n) :
    (((g + Pi.single j 1 : Fin n → ℕ) k : ℕ) : ℂ) • F (g + Pi.single j 1 - Pi.single k 1) =
      ((g k : ℕ) : ℂ) • F (g - Pi.single k 1 + Pi.single j 1) + if k = j then F g else 0 := by
  by_cases hkj : k = j
  · subst hkj
    have h1 : g + Pi.single k 1 - Pi.single k 1 = g := by
      funext i
      simp
    rcases Nat.eq_zero_or_pos (g k) with h | h
    · simp [h1, h]
    · have h2 : g - Pi.single k 1 + Pi.single k 1 = g := by
        funext i
        by_cases hi : i = k
        · subst hi
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [hi]
      simp [h1, h2, add_smul]
  · have hk : (g + Pi.single j 1 : Fin n → ℕ) k = g k := by simp [hkj]
    rcases Nat.eq_zero_or_pos (g k) with h | h
    · simp [hk, h, hkj]
    · have h2 : g + Pi.single j 1 - Pi.single k 1 = g - Pi.single k 1 + Pi.single j 1 := by
        funext i
        by_cases hi : i = k
        · subst hi
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne hkj]
          omega
        · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hi]
          omega
      simp [hk, h2, hkj]

variable (Q A) in
/-- **Existence of right derivative data**, from the PBW basis adapted to `𝔤 = 𝔮 ⊕ 𝔞`, for `𝔞`
abelian. -/
theorem exists_rightDerivativeData (hQA : IsCompl Q.toSubmodule A)
    (hA : ∀ y ∈ A, ∀ y' ∈ A, ⁅y, y'⁆ = 0) : Nonempty (RightDerivativeData Q A) := by
  classical
  let ιA : A →ₗ[ℂ] U := (UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U).toLinearMap ∘ₗ A.subtype
  have hιA : ∀ y : A, ιA y = ι (y : L) := fun y => rfl
  -- `D(x y) = D(x) y + x ⊗ y`, as an identity of bilinear maps
  let Φ : U →ₗ[ℂ] A →ₗ[ℂ] U ⊗[ℂ] A :=
    LinearMap.mk₂ ℂ (fun x y => (LinearMap.mulRight ℂ (ι (y : L))).rTensor A (derivConstr hQA x) +
      x ⊗ₜ y)
      (fun x x' y => by simp only [map_add, TensorProduct.add_tmul]; abel)
      (fun c x y => by simp only [map_smul, smul_add, TensorProduct.smul_tmul'])
      (fun x y y' => by
        have h : LinearMap.mulRight ℂ (ι ((y + y' : A) : L)) =
            LinearMap.mulRight ℂ (ι (y : L)) + LinearMap.mulRight ℂ (ι (y' : L)) := by
          ext t
          simp [mul_add]
        rw [h, LinearMap.rTensor_add, LinearMap.add_apply, TensorProduct.tmul_add]
        abel)
      (fun c x y => by
        have h : LinearMap.mulRight ℂ (ι ((c • y : A) : L)) =
            c • LinearMap.mulRight ℂ (ι (y : L)) := by
          ext t
          simp
        rw [h, LinearMap.rTensor_smul, LinearMap.smul_apply, TensorProduct.tmul_smul, smul_add])
  have hDright : ((LinearMap.mul ℂ U).compl₂ ιA).compr₂ (derivConstr hQA) = Φ := by
    refine LinearMap.ext_basis (pbwBasis hQA) (Module.finBasis ℂ A) fun e j => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.mul_apply', hιA, Φ,
      LinearMap.mk₂_apply, pbwBasis_apply, mul_assoc, monoA_mul_ι hA]
    rw [derivConstr_mul_monoA hQA (monoQ_mem_qSpan _),
      derivConstr_mul_monoA hQA (monoQ_mem_qSpan _)]
    simp only [map_sum, map_smul, LinearMap.rTensor_tmul, LinearMap.mulRight_apply, mul_assoc,
      monoA_mul_ι hA]
    rw [Finset.sum_congr rfl fun k _ => coeff_shift
      (fun g' => (monoQ Q (fun i => e (Fin.castAdd _ i)) * monoA A g') ⊗ₜ[ℂ]
        Module.finBasis ℂ A k) _ j k]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  -- `S_q(x y) = S_{q+1}(x) y`
  have hSright : ∀ q : ℕ, ((LinearMap.mul ℂ U).compl₂ ιA).compr₂ (scaleConstr hQA q) =
      ((LinearMap.mul ℂ U).compl₂ ιA) ∘ₗ scaleConstr hQA (q + 1) := by
    intro q
    refine LinearMap.ext_basis (pbwBasis hQA) (Module.finBasis ℂ A) fun e j => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.mul_apply', hιA,
      LinearMap.comp_apply, pbwBasis_apply, mul_assoc, monoA_mul_ι hA]
    rw [scaleConstr_mul_monoA hQA q (monoQ_mem_qSpan _),
      scaleConstr_mul_monoA hQA (q + 1) (monoQ_mem_qSpan _), smul_mul_assoc, mul_assoc,
      monoA_mul_ι hA]
    congr 2
    simp [Finset.sum_add_distrib, Pi.single_apply]
    ring
  have hD1 : derivConstr hQA 1 = 0 := by
    have h := derivConstr_mul_monoA hQA (one_mem_qSpan (Q := Q)) 0
    simpa [monoA_zero] using h
  have hDleft : ∀ a ∈ Q, ∀ x : U, derivConstr hQA (ι a * x) =
      (LinearMap.mulLeft ℂ (ι a)).rTensor A (derivConstr hQA x) := by
    intro a ha x
    have h : (derivConstr hQA) ∘ₗ (LinearMap.mulLeft ℂ (ι a)) =
        ((LinearMap.mulLeft ℂ (ι a)).rTensor A) ∘ₗ (derivConstr hQA) := by
      refine (pbwBasis hQA).ext fun e => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, pbwBasis_apply, ← mul_assoc]
      rw [derivConstr_mul_monoA hQA (ι_mul_mem_qSpan ha (monoQ_mem_qSpan _)),
        derivConstr_mul_monoA hQA (monoQ_mem_qSpan _)]
      simp [map_sum, LinearMap.rTensor_tmul, mul_assoc]
    exact LinearMap.congr_fun h x
  have hS1 : ∀ q : ℕ, scaleConstr hQA q 1 = (q : ℂ)⁻¹ • 1 := by
    intro q
    have h := scaleConstr_mul_monoA hQA q (one_mem_qSpan (Q := Q)) 0
    simpa [monoA_zero] using h
  have hSleft : ∀ (q : ℕ), ∀ a ∈ Q, ∀ x : U,
      scaleConstr hQA q (ι a * x) = ι a * scaleConstr hQA q x := by
    intro q a ha x
    have h : (scaleConstr hQA q) ∘ₗ (LinearMap.mulLeft ℂ (ι a)) =
        (LinearMap.mulLeft ℂ (ι a)) ∘ₗ (scaleConstr hQA q) := by
      refine (pbwBasis hQA).ext fun e => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, pbwBasis_apply, ← mul_assoc]
      rw [scaleConstr_mul_monoA hQA q (ι_mul_mem_qSpan ha (monoQ_mem_qSpan _)),
        scaleConstr_mul_monoA hQA q (monoQ_mem_qSpan _)]
      simp [mul_assoc]
    exact LinearMap.congr_fun h x
  exact ⟨⟨derivConstr hQA, scaleConstr hQA, hD1, hDleft,
    fun y x => LinearMap.congr_fun (LinearMap.congr_fun hDright x) y, hS1, hSleft,
    fun q y x => LinearMap.congr_fun (LinearMap.congr_fun (hSright q) x) y⟩⟩

end Construction

section Properties

variable {Q : LieSubalgebra ℂ L} {A : Submodule ℂ L} (R : RightDerivativeData Q A)

namespace RightDerivativeData

theorem D_right' {y : L} (hy : y ∈ A) (x : U) :
    R.D (x * ι y) = (LinearMap.mulRight ℂ (ι y)).rTensor A (R.D x) + x ⊗ₜ ⟨y, hy⟩ :=
  R.D_right ⟨y, hy⟩ x

theorem S_right' (q : ℕ) {y : L} (hy : y ∈ A) (x : U) :
    R.S q (x * ι y) = R.S (q + 1) x * ι y :=
  R.S_right q ⟨y, hy⟩ x

end RightDerivativeData

theorem mulMap_rTensor_mulLeft (a : U) (t : U ⊗[ℂ] A) :
    mulMap A ((LinearMap.mulLeft ℂ a).rTensor A t) = a * mulMap A t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add t t' ht ht' => simp [ht, ht', mul_add]

theorem mulMap_rTensor_mulRight (hA : ∀ y ∈ A, ∀ y' ∈ A, ⁅y, y'⁆ = 0) {y : L} (hy : y ∈ A)
    (t : U ⊗[ℂ] A) :
    mulMap A ((LinearMap.mulRight ℂ (ι y)).rTensor A t) = mulMap A t * ι y := by
  induction t using TensorProduct.inductionOn with
  | tmul x y' =>
    have h : ι y * ι (y' : L) = ι (y' : L) * ι y := by
      rw [← sub_eq_zero, ← ι_lie, hA _ hy _ y'.2, map_zero]
    rw [LinearMap.rTensor_tmul, mulMap_tmul, mulMap_tmul, LinearMap.mulRight_apply, mul_assoc,
      mul_assoc, h]
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, add_mul]

variable (hQA : Q.toSubmodule ⊔ A = ⊤) (hA : ∀ y ∈ A, ∀ y' ∈ A, ⁅y, y'⁆ = 0)
include hQA hA

namespace RightDerivativeData

/-- **Euler identity.** `Σ D(S_q x) + q S_q x = x` for `q ≥ 1`, where `Σ` multiplies out
`U(𝔤) ⊗ 𝔞 → U(𝔤)`. -/
theorem euler (x : U) {q : ℕ} (hq : q ≠ 0) :
    mulMap A (R.D (R.S q x)) + (q : ℂ) • R.S q x = x := by
  revert q
  refine induction_on hQA (C := fun x => ∀ {q : ℕ}, q ≠ 0 →
    mulMap A (R.D (R.S q x)) + (q : ℂ) • R.S q x = x) ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro q _
    simp
  · intro x y hx hy q hq
    simp only [map_add, smul_add]
    rw [add_add_add_comm, hx hq, hy hq]
  · intro c x hx q hq
    simp only [map_smul]
    rw [smul_comm (q : ℂ) c, ← smul_add, hx hq]
  · intro q hq
    rw [R.S_one, map_smul, map_smul, R.D_one, map_zero, smul_zero, zero_add, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hq), one_smul]
  · intro a ha x hx q hq
    rw [R.S_left q a ha, R.D_left a ha, mulMap_rTensor_mulLeft, ← mul_smul_comm, ← mul_add, hx hq]
  · intro y hy x hx q hq
    rw [R.S_right' q hy, R.D_right' hy, map_add, mulMap_rTensor_mulRight hA hy, mulMap_tmul]
    have h := hx (q := q + 1) (Nat.succ_ne_zero q)
    calc _ = (mulMap A (R.D (R.S (q + 1) x)) + ((q + 1 : ℕ) : ℂ) • R.S (q + 1) x) * ι y := by
          simp only [add_mul, smul_mul_assoc, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          abel
      _ = x * ι y := by rw [h]

/-- The Euler identity in degree `0`, on `U(𝔤) 𝔞`. -/
theorem euler_zero_mul (x : U) {y : L} (hy : y ∈ A) :
    mulMap A (R.D (R.S 0 (x * ι y))) = x * ι y := by
  rw [R.S_right' 0 hy, R.D_right' hy, map_add, mulMap_rTensor_mulRight hA hy, mulMap_tmul]
  have h := R.euler hQA hA x (q := 1) one_ne_zero
  rw [Nat.cast_one, one_smul] at h
  simp only [Nat.zero_add, ← add_mul, h]

/-- The Euler identity in degree `0` holds on the left ideal `U(𝔤) 𝔞`. -/
theorem euler_zero {x : U}
    (hx : x ∈ Submodule.span U ((UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U) '' (A : Set L))) :
    mulMap A (R.D (R.S 0 x)) = x := by
  let N : Submodule U U :=
    { carrier := {x | mulMap A (R.D (R.S 0 x)) = x ∧ ∀ w : U, mulMap A (R.D (R.S 0 (w * x))) = w * x}
      add_mem' := fun {x x'} hx hx' => ⟨by simp [hx.1, hx'.1], fun w => by
        simp [mul_add, hx.2 w, hx'.2 w]⟩
      zero_mem' := ⟨by simp, fun w => by simp⟩
      smul_mem' := fun c x hx => ⟨by
        simp only [smul_eq_mul]; exact hx.2 c, fun w => by
        simp only [smul_eq_mul, ← mul_assoc]; exact hx.2 (w * c)⟩ }
  have hle : Submodule.span U ((UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U) '' (A : Set L)) ≤ N := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, fun w => R.euler_zero_mul hQA hA w hy⟩
    simpa using R.euler_zero_mul hQA hA 1 hy
  exact (hle hx).1

end RightDerivativeData

end Properties

section Equivariance

/-- The algebra endomorphism of `U(𝔤)` induced by a Lie algebra endomorphism `φ` of `𝔤`. -/
def envMap (φ : L →ₗ⁅ℂ⁆ L) : U →ₐ[ℂ] U :=
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U).comp φ)

theorem envMap_ι (φ : L →ₗ⁅ℂ⁆ L) (x : L) : envMap φ (ι x) = ι (φ x) := by
  simp [envMap]

/-- The commutator `x ↦ X x − x X` with `X ∈ 𝔤`, a derivation of `U(𝔤)` extending `ad X`. -/
def envAd (X : L) : U →ₗ[ℂ] U :=
  LinearMap.mulLeft ℂ (ι X) - LinearMap.mulRight ℂ (ι X)

theorem envAd_apply (X : L) (x : U) : envAd X x = ι X * x - x * ι X := rfl

theorem envAd_ι_mul (X a : L) (x : U) : envAd X (ι a * x) = ι ⁅X, a⁆ * x + ι a * envAd X x := by
  simp only [envAd_apply, ι_lie]
  noncomm_ring

theorem envAd_mul_ι (X y : L) (x : U) : envAd X (x * ι y) = envAd X x * ι y + x * ι ⁅X, y⁆ := by
  simp only [envAd_apply, ι_lie]
  noncomm_ring

variable {A : Submodule ℂ L}

theorem rTensor_map_comm {f h₁ h₂ : U →ₗ[ℂ] U} {g : A →ₗ[ℂ] A}
    (hc : ∀ w, f (h₁ w) = h₂ (f w)) (t : U ⊗[ℂ] A) :
    h₂.rTensor A (TensorProduct.map f g t) = TensorProduct.map f g (h₁.rTensor A t) := by
  induction t using TensorProduct.inductionOn with
  | tmul w y => simp [hc]
  | add t t' ht ht' => simp only [map_add, ht, ht']

theorem rTensor_lTensor_comm (f : U →ₗ[ℂ] U) (g : A →ₗ[ℂ] A) (t : U ⊗[ℂ] A) :
    f.rTensor A (g.lTensor U t) = g.lTensor U (f.rTensor A t) := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor]

variable {Q : LieSubalgebra ℂ L} (R : RightDerivativeData Q A) (hQA : Q.toSubmodule ⊔ A = ⊤)
include hQA

namespace RightDerivativeData

/-- **Equivariance of `S_q`** under a Lie algebra endomorphism preserving `𝔮` and `𝔞`. -/
theorem S_envMap (φ : L →ₗ⁅ℂ⁆ L) (hφQ : ∀ a ∈ Q, φ a ∈ Q) (hφA : ∀ y ∈ A, φ y ∈ A) (x : U)
    (q : ℕ) : R.S q (envMap φ x) = envMap φ (R.S q x) := by
  revert q
  refine induction_on hQA (C := fun x => ∀ q, R.S q (envMap φ x) = envMap φ (R.S q x))
    ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro q
    simp
  · intro x y hx hy q
    simp only [map_add, hx q, hy q]
  · intro c x hx q
    simp only [map_smul, hx q]
  · intro q
    rw [map_one, R.S_one, map_smul, map_one]
  · intro a ha x hx q
    rw [map_mul, envMap_ι, R.S_left q _ (hφQ a ha), hx q, R.S_left q a ha, map_mul, envMap_ι]
  · intro y hy x hx q
    rw [map_mul, envMap_ι, R.S_right' q (hφA y hy), hx (q + 1), R.S_right' q hy, map_mul,
      envMap_ι]

/-- **Equivariance of `D`** under a Lie algebra endomorphism `φ` preserving `𝔮` and `𝔞`:
`D(φ x) = (φ ⊗ φ|_𝔞)(D x)`. -/
theorem D_envMap (φ : L →ₗ⁅ℂ⁆ L) (hφQ : ∀ a ∈ Q, φ a ∈ Q) (hφA : ∀ y ∈ A, φ y ∈ A) (x : U) :
    R.D (envMap φ x) =
      TensorProduct.map (envMap φ).toLinearMap (φ.toLinearMap.restrict hφA) (R.D x) := by
  refine induction_on hQA (C := fun x => R.D (envMap φ x) =
      TensorProduct.map (envMap φ).toLinearMap (φ.toLinearMap.restrict hφA) (R.D x))
    ?_ ?_ ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro c x hx
    simp only [map_smul, hx]
  · rw [map_one, R.D_one, map_zero]
  · intro a ha x hx
    rw [map_mul, envMap_ι, R.D_left _ (hφQ a ha), hx, R.D_left a ha]
    exact rTensor_map_comm (fun w => show envMap φ (ι a * w) = ι (φ a) * envMap φ w by
      rw [map_mul, envMap_ι]) _
  · intro y hy x hx
    rw [map_mul, envMap_ι, R.D_right' (hφA y hy), hx, R.D_right' hy, map_add,
      rTensor_map_comm (h₁ := LinearMap.mulRight ℂ (ι y))
        (fun w => show envMap φ (w * ι y) = envMap φ w * ι (φ y) by rw [map_mul, envMap_ι])]
    rfl

/-- **Equivariance of `S_q`** under the derivation `envAd X`, for `ad X` preserving `𝔮`
and `𝔞`. -/
theorem S_envAd (X : L) (hXQ : ∀ a ∈ Q, ⁅X, a⁆ ∈ Q) (hXA : ∀ y ∈ A, ⁅X, y⁆ ∈ A) (x : U)
    (q : ℕ) : R.S q (envAd X x) = envAd X (R.S q x) := by
  revert q
  refine induction_on hQA (C := fun x => ∀ q, R.S q (envAd X x) = envAd X (R.S q x))
    ?_ ?_ ?_ ?_ ?_ ?_ x
  · intro q
    simp
  · intro x y hx hy q
    simp only [map_add, hx q, hy q]
  · intro c x hx q
    simp only [map_smul, hx q]
  · intro q
    rw [R.S_one, map_smul, envAd_apply, mul_one, one_mul, sub_self, map_zero, smul_zero]
  · intro a ha x hx q
    rw [envAd_ι_mul, map_add, R.S_left q _ (hXQ a ha), R.S_left q a ha, hx q, R.S_left q a ha,
      envAd_ι_mul]
  · intro y hy x hx q
    rw [envAd_mul_ι, map_add, R.S_right' q hy, R.S_right' q (hXA y hy), hx (q + 1),
      R.S_right' q hy, envAd_mul_ι]

/-- **Equivariance of `D`** under the derivation `envAd X`:
`D(X x − x X) = (ad X ⊗ 1 + 1 ⊗ ad X)(D x)`. -/
theorem D_envAd (X : L) (hXQ : ∀ a ∈ Q, ⁅X, a⁆ ∈ Q) (hXA : ∀ y ∈ A, ⁅X, y⁆ ∈ A) (x : U) :
    R.D (envAd X x) = (envAd X).rTensor A (R.D x) +
      ((LieAlgebra.ad ℂ L X : Module.End ℂ L).restrict
        (fun y hy => by simpa using hXA y hy)).lTensor U (R.D x) := by
  set adA : A →ₗ[ℂ] A := (LieAlgebra.ad ℂ L X : Module.End ℂ L).restrict
    (fun y hy => by simpa using hXA y hy) with hadA
  refine induction_on hQA (C := fun x => R.D (envAd X x) = (envAd X).rTensor A (R.D x) +
      adA.lTensor U (R.D x)) ?_ ?_ ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
    abel
  · intro c x hx
    simp only [map_smul, hx, smul_add]
  · rw [envAd_apply, mul_one, one_mul, sub_self, map_zero, R.D_one, map_zero, map_zero,
      add_zero]
  · intro a ha x hx
    have hcomp : envAd X ∘ₗ LinearMap.mulLeft ℂ (ι a) =
        LinearMap.mulLeft ℂ (ι ⁅X, a⁆) + LinearMap.mulLeft ℂ (ι a) ∘ₗ envAd X := by
      ext w
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply, envAd_ι_mul]
    have h1 : (envAd X).rTensor A ((LinearMap.mulLeft ℂ (ι a)).rTensor A (R.D x)) =
        (LinearMap.mulLeft ℂ (ι ⁅X, a⁆)).rTensor A (R.D x) +
          (LinearMap.mulLeft ℂ (ι a)).rTensor A ((envAd X).rTensor A (R.D x)) := by
      rw [← LinearMap.rTensor_comp_apply, hcomp, LinearMap.rTensor_add, LinearMap.add_apply,
        LinearMap.rTensor_comp_apply]
    rw [envAd_ι_mul, map_add, R.D_left _ (hXQ a ha), R.D_left a ha, hx, R.D_left a ha, map_add,
      h1, rTensor_lTensor_comm]
    abel
  · intro y hy x hx
    have hcomp : envAd X ∘ₗ LinearMap.mulRight ℂ (ι y) =
        LinearMap.mulRight ℂ (ι y) ∘ₗ envAd X + LinearMap.mulRight ℂ (ι ⁅X, y⁆) := by
      ext w
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply, envAd_mul_ι]
    have hy' : adA ⟨y, hy⟩ = ⟨⁅X, y⁆, hXA y hy⟩ := by
      ext
      simp [hadA]
    have h2 : (envAd X).rTensor A ((LinearMap.mulRight ℂ (ι y)).rTensor A (R.D x)) =
        (LinearMap.mulRight ℂ (ι y)).rTensor A ((envAd X).rTensor A (R.D x)) +
          (LinearMap.mulRight ℂ (ι ⁅X, y⁆)).rTensor A (R.D x) := by
      rw [← LinearMap.rTensor_comp_apply, hcomp, LinearMap.rTensor_add, LinearMap.add_apply,
        LinearMap.rTensor_comp_apply]
    rw [envAd_mul_ι, map_add, R.D_right' hy, R.D_right' (hXA y hy), hx, R.D_right' hy, map_add,
      map_add, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hy', h2,
      rTensor_lTensor_comm]
    abel

end RightDerivativeData

end Equivariance

end Langlands.Algebra.EnvelopingRightDerivative
