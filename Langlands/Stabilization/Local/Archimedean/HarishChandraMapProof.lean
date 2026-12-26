import Langlands.Stabilization.Local.Archimedean.HarishChandraMapRoots
import Langlands.Algebra.CommutativePolarization
import Langlands.Algebra.SymmetricTensorSymmetrization
import Langlands.Algebra.LieEnvelopingSymbol
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Flat.Basic

/-! # Harish-Chandra's isomorphism for a regular twist -/

noncomputable section

set_option autoImplicit false

open LieModule TensorProduct MvPolynomial
open Langlands.Algebra.UniversalEnveloping Langlands.Algebra.LieEnvelopingSymbol

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

local notation "U" => UniversalEnvelopingAlgebra ℂ L

theorem twistedCommutator_apply (σ : L →ₗ[ℂ] L) (x : L) (Y : U) :
    twistedCommutator σ x Y =
      Y * UniversalEnvelopingAlgebra.ι ℂ (σ x) - UniversalEnvelopingAlgebra.ι ℂ x * Y := by
  simp [twistedCommutator]

theorem symmetricHarishChandraMap_tmul (σ : L →ₗ[ℂ] L) (x : rootSubmodule H) (d : ℕ)
    (hx : TensorAlgebra.ι ℂ x ^ d ∈ symmetricTensors (rootSubmodule H))
    (s : SymmetricAlgebra ℂ H) :
    symmetricHarishChandraMap H σ (⟨TensorAlgebra.ι ℂ x ^ d, hx⟩ ⊗ₜ s) =
      (twistedCommutator σ (x : L) ^ d) (cartanEnveloping H s) := by
  simp [symmetricHarishChandraMap, harishChandraMap, twistedCommutatorAlgebra]

theorem cartanEnveloping_prod (l : List H) :
    cartanEnveloping H ((l.map (SymmetricAlgebra.ι ℂ H)).prod) =
      symmetricAlgebraSymmetrize ℂ L (((l.map Subtype.val).map (SymmetricAlgebra.ι ℂ L)).prod) := by
  simp only [cartanEnveloping, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_list_prod,
    List.map_map]
  congr 3
  funext h
  exact SymmetricAlgebra.lift_ι_apply _ h

theorem cartanEnveloping_prod_mem (l : List H) :
    cartanEnveloping H ((l.map (SymmetricAlgebra.ι ℂ H)).prod) ∈
      degreeFiltration ℂ L l.length := by
  rw [cartanEnveloping_prod]
  simpa using symmetricAlgebraSymmetrize_prod_mem ℂ L (l.map Subtype.val)

section Symbol

variable {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I ℂ L) {bs : List I}
  (hbs : bs.Nodup) (hall : ∀ c, c ∈ bs)

theorem one_mem_degreeFiltration_zero : (1 : U) ∈ degreeFiltration ℂ L 0 := by
  rw [degreeFiltration_zero]
  exact Submodule.one_le.mp le_rfl

theorem ι_mem_degreeFiltration_one (y : L) :
    UniversalEnvelopingAlgebra.ι ℂ y ∈ degreeFiltration ℂ L 1 := by
  rw [degreeFiltration_one]
  exact generator_mem_degreeOne ℂ L y

theorem symbol_one_ι (y : L) :
    symbol b hbs hall 1 (UniversalEnvelopingAlgebra.ι ℂ y) = ξ b y := by
  have h := symbol_ι_mul b hbs hall y one_mem_degreeFiltration_zero
  rwa [mul_one, symbol_one, mul_one] at h

theorem symbol_cartanEnveloping_prod (l : List H) :
    symbol b hbs hall l.length (cartanEnveloping H ((l.map (SymmetricAlgebra.ι ℂ H)).prod)) =
      (l.map fun h : H => ξ b (h : L)).prod := by
  rw [cartanEnveloping_prod]
  by_cases hnil : l = []
  · subst hnil
    simpa using symbol_one b hbs hall
  · have hl : 0 < l.length := List.length_pos_iff.mpr hnil
    have hdiff := symmetricAlgebraSymmetrize_prod_sub_word_mem ℂ L (l.map Subtype.val)
    rw [List.length_map] at hdiff
    have h0 := symbol_eq_zero_of_mem b hbs hall (Nat.sub_lt hl Nat.one_pos) hdiff
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, symbol_word_of_length_eq' b hbs hall _ (List.length_map _), List.map_map]
    rfl

theorem twistedCommutator_pow_symbol (σ : L →ₗ[ℂ] L) (x : L) {n : ℕ} {Y : U}
    (hY : Y ∈ degreeFiltration ℂ L n) (d : ℕ) :
    (twistedCommutator σ x ^ d) Y ∈ degreeFiltration ℂ L (d + n) ∧
      symbol b hbs hall (d + n) ((twistedCommutator σ x ^ d) Y) =
        (ξ b (σ x) - ξ b x) ^ d * symbol b hbs hall n Y := by
  induction d with
  | zero => simpa using hY
  | succ d ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [pow_succ', Module.End.mul_apply, twistedCommutator_apply]
    have hA := mul_mem_degreeFiltration ℂ L h1 (ι_mem_degreeFiltration_one (σ x))
    have hB := mul_mem_degreeFiltration ℂ L (ι_mem_degreeFiltration_one x) h1
    have he : d + 1 + n = d + n + 1 := by omega
    rw [he]
    rw [show 1 + (d + n) = d + n + 1 by omega] at hB
    refine ⟨sub_mem hA hB, ?_⟩
    rw [map_sub, symbol_mul b hbs hall h1 (ι_mem_degreeFiltration_one (σ x)),
      symbol_ι_mul b hbs hall x h1, h2, symbol_one_ι]
    ring

end Symbol

section Polynomial

variable {ς : Type*} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable (f : V →ₗ[ℂ] MvPolynomial ς ℂ) (g : W →ₗ[ℂ] MvPolynomial ς ℂ) in
/-- The span of the products `f(x)^d g(w₁) ⋯ g(wₑ)` with `d + e ≤ n`. -/
def powerProductSpan (n : ℕ) : Submodule ℂ (MvPolynomial ς ℂ) :=
  Submodule.span ℂ {p | ∃ (x : V) (d : ℕ) (l : List W), d + l.length ≤ n ∧
    f x ^ d * (l.map g).prod = p}

variable {f : V →ₗ[ℂ] MvPolynomial ς ℂ} {g : W →ₗ[ℂ] MvPolynomial ς ℂ}

theorem powerProductSpan_mono {m n : ℕ} (h : m ≤ n) :
    powerProductSpan f g m ≤ powerProductSpan f g n :=
  Submodule.span_mono fun _ ⟨x, d, l, hl, hp⟩ => ⟨x, d, l, hl.trans h, hp⟩

theorem gen_mem_powerProductSpan (x : V) (d : ℕ) (l : List W) :
    f x ^ d * (l.map g).prod ∈ powerProductSpan f g (d + l.length) :=
  Submodule.subset_span ⟨x, d, l, le_rfl, rfl⟩

theorem pow_mul_pow_mul_mem_powerProductSpan (x y : V) (d e : ℕ) (l : List W) :
    f x ^ d * f y ^ e * (l.map g).prod ∈ powerProductSpan f g (d + e + l.length) := by
  have hprod : f x ^ d * f y ^ e =
      ∏ i : Fin (d + e), f (Fin.append (fun _ : Fin d => x) (fun _ : Fin e => y) i) := by
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right, Finset.prod_const]
  have hspan := Langlands.Algebra.Polarization.prod_mem_span_pow f (d + e)
    (Fin.append (fun _ : Fin d => x) (fun _ : Fin e => y))
  rw [← hprod] at hspan
  have hle : Submodule.span ℂ (Set.range fun z : V => f z ^ (d + e)) ≤
      (powerProductSpan f g (d + e + l.length)).comap
        (LinearMap.mulRight ℂ (l.map g).prod) := by
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    exact gen_mem_powerProductSpan z (d + e) l
  exact hle hspan

theorem mul_mem_powerProductSpan {a c : ℕ} {p r : MvPolynomial ς ℂ}
    (hp : p ∈ powerProductSpan f g a) (hr : r ∈ powerProductSpan f g c) :
    p * r ∈ powerProductSpan f g (a + c) := by
  have h := Submodule.mul_mem_mul hp hr
  unfold powerProductSpan at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨_, ⟨x, d, l, hl, rfl⟩, _, ⟨y, e, m, hm, rfl⟩, rfl⟩
  have heq : f x ^ d * (l.map g).prod * (f y ^ e * (m.map g).prod) =
      f x ^ d * f y ^ e * ((l ++ m).map g).prod := by
    rw [List.map_append, List.prod_append]
    ring
  show f x ^ d * (l.map g).prod * (f y ^ e * (m.map g).prod) ∈ powerProductSpan f g (a + c)
  rw [heq]
  refine powerProductSpan_mono ?_ (pow_mul_pow_mul_mem_powerProductSpan x y d e (l ++ m))
  rw [List.length_append]
  omega

theorem one_mem_powerProductSpan : (1 : MvPolynomial ς ℂ) ∈ powerProductSpan f g 0 := by
  simpa using gen_mem_powerProductSpan (f := f) (g := g) 0 0 []

theorem apply_mem_powerProductSpan_left (x : V) : f x ∈ powerProductSpan f g 1 := by
  simpa using gen_mem_powerProductSpan (f := f) (g := g) x 1 []

theorem apply_mem_powerProductSpan_right (w : W) : g w ∈ powerProductSpan f g 1 := by
  simpa using gen_mem_powerProductSpan (f := f) (g := g) 0 0 [w]

theorem pow_mem_powerProductSpan {p : MvPolynomial ς ℂ} (hp : p ∈ powerProductSpan f g 1)
    (k : ℕ) : p ^ k ∈ powerProductSpan f g k := by
  induction k with
  | zero => simpa using one_mem_powerProductSpan
  | succ k ih =>
    rw [pow_succ]
    exact mul_mem_powerProductSpan ih hp

theorem monomial_mem_powerProductSpan (hX : ∀ c, X c ∈ powerProductSpan f g 1)
    (α : ς →₀ ℕ) : monomial α (1 : ℂ) ∈ powerProductSpan f g α.degree := by
  classical
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, Finsupp.degree_apply]
  induction α.support using Finset.induction_on with
  | empty => simpa using one_mem_powerProductSpan
  | insert c T hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    exact mul_mem_powerProductSpan (pow_mem_powerProductSpan (hX c) _) ih

theorem mem_powerProductSpan_of_totalDegree_le (hX : ∀ c, X c ∈ powerProductSpan f g 1)
    {p : MvPolynomial ς ℂ} {n : ℕ} (hp : p.totalDegree ≤ n) : p ∈ powerProductSpan f g n := by
  classical
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hmon : monomial s (p.coeff s) = p.coeff s • monomial s (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmon]
  refine Submodule.smul_mem _ _ (powerProductSpan_mono ?_ (monomial_mem_powerProductSpan hX s))
  exact (le_totalDegree hs).trans hp

theorem isHomogeneous_gen (hf : ∀ x, (f x).IsHomogeneous 1) (hg : ∀ w, (g w).IsHomogeneous 1)
    (x : V) (d : ℕ) (l : List W) :
    (f x ^ d * (l.map g).prod).IsHomogeneous (d + l.length) := by
  refine IsHomogeneous.mul ?_ ?_
  · simpa using (hf x).pow d
  · induction l with
    | nil => simpa using isHomogeneous_one ς ℂ
    | cons w l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      exact (hg w).mul ih

theorem homogeneousComponent_totalDegree_ne_zero {p : MvPolynomial ς ℂ} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    (fun s => s.sum fun _ e => e)
  intro h0
  have hdeg : s.degree = p.totalDegree := by
    rw [totalDegree, hsup, Finsupp.degree_apply]
    rfl
  have hc : (homogeneousComponent p.totalDegree p).coeff s = 0 := by
    rw [h0]
    simp
  rw [coeff_homogeneousComponent, hdeg] at hc
  exact (mem_support_iff.mp hs) (by simpa using hc)

end Polynomial

section Abstract

variable {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I ℂ L) {bs : List I}
  (hbs : bs.Nodup) (hall : ∀ c, c ∈ bs)
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

omit [DecidableEq I] in
theorem ξ_isHomogeneous (y : L) : (ξ b y).IsHomogeneous 1 := by
  rw [ξ_apply]
  refine IsHomogeneous.sum _ _ _ fun c _ => ?_
  exact (mem_homogeneousSubmodule _ _).mp
    (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X ℂ c)))

/-- A linear map from polynomials to `U(𝔤)` that is compatible with the symbols on a family of
homogeneous spanning products is bijective. -/
theorem bijective_of_symbol (f : V →ₗ[ℂ] MvPolynomial I ℂ) (g : W →ₗ[ℂ] MvPolynomial I ℂ)
    (Φ : MvPolynomial I ℂ →ₗ[ℂ] U)
    (hf : ∀ x, (f x).IsHomogeneous 1) (hg : ∀ w, (g w).IsHomogeneous 1)
    (hX : ∀ c, X c ∈ powerProductSpan f g 1)
    (hΦ : ∀ (x : V) (d : ℕ) (l : List W), Φ (f x ^ d * (l.map g).prod) ∈ degreeFiltration ℂ L (d + l.length) ∧
      symbol b hbs hall (d + l.length) (Φ (f x ^ d * (l.map g).prod)) =
        f x ^ d * (l.map g).prod) :
    Function.Bijective Φ := by
  have hC : ∀ n, ∀ p ∈ powerProductSpan f g n, Φ p ∈ degreeFiltration ℂ L n ∧
      symbol b hbs hall n (Φ p) = homogeneousComponent n p := by
    intro n p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨x, d, l, hl, rfl⟩ := hp
      obtain ⟨h1, h2⟩ := hΦ x d l
      refine ⟨degreeFiltration_mono ℂ L hl h1, ?_⟩
      rw [homogeneousComponent_of_mem (isHomogeneous_gen hf hg x d l)]
      split_ifs with h
      · subst h
        exact h2
      · exact symbol_eq_zero_of_mem b hbs hall (lt_of_le_of_ne hl (Ne.symm h)) h1
    | zero => simp
    | add p r _ _ hp hr =>
      rw [map_add]
      exact ⟨add_mem hp.1 hr.1, by rw [map_add, hp.2, hr.2, map_add]⟩
    | smul t p _ hp =>
      rw [map_smul]
      exact ⟨Submodule.smul_mem _ t hp.1, by rw [map_smul, hp.2, map_smul]⟩
  have hsymb : ∀ n (P : U), symbol b hbs hall n P ∈ powerProductSpan f g n ∧
      homogeneousComponent n (symbol b hbs hall n P) = symbol b hbs hall n P := fun n P =>
    ⟨mem_powerProductSpan_of_totalDegree_le hX
      (homogeneousComponent_isHomogeneous n _).totalDegree_le,
     homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous n _)⟩
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    by_contra hne
    obtain ⟨-, h2⟩ := hC _ p (mem_powerProductSpan_of_totalDegree_le hX le_rfl)
    rw [hp, map_zero] at h2
    exact homogeneousComponent_totalDegree_ne_zero hne h2.symm
  · intro P
    obtain ⟨n, hn⟩ := exists_mem_degreeFiltration ℂ L P
    induction n generalizing P with
    | zero =>
      obtain ⟨hp, hpp⟩ := hsymb 0 P
      obtain ⟨h1, h2⟩ := hC 0 _ hp
      refine ⟨symbol b hbs hall 0 P, ?_⟩
      have h0 : P - Φ (symbol b hbs hall 0 P) = 0 :=
        eq_zero_of_mem_zero_of_symbol_eq_zero b hbs hall (sub_mem hn h1)
          (by rw [map_sub, h2, hpp, sub_self])
      exact (sub_eq_zero.mp h0).symm
    | succ n ih =>
      obtain ⟨hp, hpp⟩ := hsymb (n + 1) P
      obtain ⟨h1, h2⟩ := hC (n + 1) _ hp
      have hlow : P - Φ (symbol b hbs hall (n + 1) P) ∈ degreeFiltration ℂ L n :=
        mem_degreeFiltration_of_symbol_eq_zero b hbs hall (sub_mem hn h1)
          (by rw [map_sub, h2, hpp, sub_self])
      obtain ⟨r, hr⟩ := ih _ hlow
      exact ⟨r + symbol b hbs hall (n + 1) P, by rw [map_add, hr, sub_add_cancel]⟩

end Abstract

section Concrete

variable [FiniteDimensional ℂ L]

/-- If `𝔮` is complementary to `𝔥` and `x ↦ σ x - x` restricts to an automorphism of `𝔮`, then
`Γ_σ : Sym(𝔮) ⊗ Sym(𝔥) → U(𝔤)` is bijective. -/
theorem symmetricHarishChandraMap_bijective_of_isCompl (σ : L →ₗ[ℂ] L)
    (hc : IsCompl (rootSubmodule H) H.toSubmodule)
    (τ : rootSubmodule H ≃ₗ[ℂ] rootSubmodule H) (hτ : ∀ x, (τ x : L) = σ x - x) :
    Function.Bijective (symmetricHarishChandraMap H σ) := by
  classical
  have : FiniteDimensional ℂ H := FiniteDimensional.finiteDimensional_submodule H.toSubmodule
  let Iq := Fin (Module.finrank ℂ (rootSubmodule H))
  let Ih := Fin (Module.finrank ℂ H)
  let bq0 := Module.finBasis ℂ (rootSubmodule H)
  let bq := bq0.map τ.symm
  let bh := Module.finBasis ℂ H
  let b : Module.Basis (Iq ⊕ Ih) ℂ L :=
    (bq0.prod bh).map (Submodule.prodEquivOfIsCompl (rootSubmodule H) H.toSubmodule hc)
  have hbl : ∀ i, b (Sum.inl i) = (bq0 i : L) := fun i => by
    simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply]
    exact (Submodule.coe_prodEquivOfIsCompl' _ _ hc _).trans (by simp)
  have hbr : ∀ j, b (Sum.inr j) = (bh j : L) := fun j => by
    simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply]
    exact (Submodule.coe_prodEquivOfIsCompl' _ _ hc _).trans (by simp)
  let bs := (Finset.univ : Finset (Iq ⊕ Ih)).toList
  have hbs : bs.Nodup := Finset.nodup_toList _
  have hall : ∀ c, c ∈ bs := fun c => Finset.mem_toList.mpr (Finset.mem_univ c)
  let f : rootSubmodule H →ₗ[ℂ] MvPolynomial (Iq ⊕ Ih) ℂ :=
    ξ b ∘ₗ (rootSubmodule H).subtype ∘ₗ τ.toLinearMap
  let g : H →ₗ[ℂ] MvPolynomial (Iq ⊕ Ih) ℂ := ξ b ∘ₗ (H.incl : H →ₗ[ℂ] L)
  have hf : ∀ x, f x = ξ b (σ x) - ξ b x := fun x => by
    simp only [f, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, hτ, map_sub]
  have hg : ∀ h : H, g h = ξ b (h : L) := fun h => rfl
  -- The identification `Θ : Sym(𝔮) ⊗ Sym(𝔥) ≅ ℂ[Iq ⊕ Ih]`.
  let A : symmetricTensors (rootSubmodule H) →ₗ[ℂ] MvPolynomial Iq ℂ :=
    (SymmetricAlgebra.equivMvPolynomial bq).toLinearMap ∘ₗ
      (SymmetricAlgebra.algHom ℂ (rootSubmodule H)).toLinearMap ∘ₗ
        (symmetricTensors (rootSubmodule H)).subtype
  have hA : Function.Injective A := by
    refine (SymmetricAlgebra.equivMvPolynomial bq).injective.comp ?_
    intro s t hst
    exact Subtype.ext
      (Langlands.Algebra.SymmetricTensorSymmetrization.algHom_injOn s.2 t.2 hst)
  let E := tensorEquivSum ℂ Iq Ih ℂ
  let Θ : symmetricTensors (rootSubmodule H) ⊗[ℂ] SymmetricAlgebra ℂ H →ₗ[ℂ]
      MvPolynomial (Iq ⊕ Ih) ℂ :=
    E.toLinearMap ∘ₗ TensorProduct.map A (SymmetricAlgebra.equivMvPolynomial bh).toLinearMap
  have hΘinj : Function.Injective Θ :=
    E.injective.comp (TensorProduct.map_injective_of_flat_flat _ _ hA
      (SymmetricAlgebra.equivMvPolynomial bh).injective)
  have hEl : ∀ x : rootSubmodule H,
      E (SymmetricAlgebra.equivMvPolynomial bq (SymmetricAlgebra.ι ℂ _ x) ⊗ₜ 1) = f x := by
    intro x
    have h : E.toLinearMap ∘ₗ (TensorProduct.mk ℂ _ (MvPolynomial Ih ℂ)).flip 1 ∘ₗ
        (SymmetricAlgebra.equivMvPolynomial bq).toLinearMap ∘ₗ
          SymmetricAlgebra.ι ℂ (rootSubmodule H) = f := by
      refine bq.ext fun i => ?_
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        SymmetricAlgebra.equivMvPolynomial_ι_apply, TensorProduct.mk_apply, LinearMap.flip_apply,
        E, tensorEquivSum_X_tmul_one]
      simp [f, bq, ← hbl]
    exact LinearMap.congr_fun h x
  have hEr : ∀ h : H,
      E (1 ⊗ₜ SymmetricAlgebra.equivMvPolynomial bh (SymmetricAlgebra.ι ℂ H h)) = g h := by
    intro h
    have h' : E.toLinearMap ∘ₗ (TensorProduct.mk ℂ (MvPolynomial Iq ℂ) _ 1) ∘ₗ
        (SymmetricAlgebra.equivMvPolynomial bh).toLinearMap ∘ₗ SymmetricAlgebra.ι ℂ H = g := by
      refine bh.ext fun j => ?_
      simp [g, E]
      rw [← hbr, ξ_basis]
    exact LinearMap.congr_fun h' h
  have hEprod : ∀ l : List H,
      E (1 ⊗ₜ (l.map fun h => SymmetricAlgebra.equivMvPolynomial bh (SymmetricAlgebra.ι ℂ H h)).prod)
        = (l.map g).prod := by
    intro l
    induction l with
    | nil => simp [← Algebra.TensorProduct.one_def]
    | cons h l ih =>
      have hsplit : ∀ a c : MvPolynomial Ih ℂ,
          (1 : MvPolynomial Iq ℂ) ⊗ₜ[ℂ] (a * c) = (1 ⊗ₜ a) * (1 ⊗ₜ c) := fun a c => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [List.map_cons, List.prod_cons, hsplit, map_mul, hEr, ih, List.map_cons, List.prod_cons]
  have hΘgen : ∀ (x : rootSubmodule H) (d : ℕ) (l : List H)
      (hx : TensorAlgebra.ι ℂ x ^ d ∈ symmetricTensors (rootSubmodule H)),
      Θ (⟨TensorAlgebra.ι ℂ x ^ d, hx⟩ ⊗ₜ (l.map (SymmetricAlgebra.ι ℂ H)).prod) =
        f x ^ d * (l.map g).prod := by
    intro x d l hx
    have hAx : A ⟨_, hx⟩ =
        (SymmetricAlgebra.equivMvPolynomial bq (SymmetricAlgebra.ι ℂ _ x)) ^ d := by
      simp only [A, LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
        AlgEquiv.toLinearMap_apply, map_pow]
      rfl
    have hRl : SymmetricAlgebra.equivMvPolynomial bh (l.map (SymmetricAlgebra.ι ℂ H)).prod =
        (l.map fun h => SymmetricAlgebra.equivMvPolynomial bh (SymmetricAlgebra.ι ℂ H h)).prod := by
      rw [map_list_prod, List.map_map]
      rfl
    have hsplit : ∀ (a : MvPolynomial Iq ℂ) (c : MvPolynomial Ih ℂ),
        (a ^ d) ⊗ₜ[ℂ] c = (a ⊗ₜ[ℂ] (1 : MvPolynomial Ih ℂ)) ^ d * (1 ⊗ₜ c) := fun a c => by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
    simp only [Θ, LinearMap.comp_apply, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply]
    rw [hAx, hRl, hsplit, map_mul, map_pow, hEl, hEprod]
  have hX : ∀ c, X c ∈ powerProductSpan f g 1 := by
    rintro (i | j)
    · have hXi : X (Sum.inl i) = f (bq i) := by
        simp [f, bq, ← hbl]
      rw [hXi]
      exact apply_mem_powerProductSpan_left _
    · have hXj : X (Sum.inr j) = g (bh j) := by
        rw [hg, ← hbr, ξ_basis]
      rw [hXj]
      exact apply_mem_powerProductSpan_right _
  have hΘsurj : Function.Surjective Θ := by
    intro p
    have hp := mem_powerProductSpan_of_totalDegree_le hX (le_refl p.totalDegree)
    have hle : powerProductSpan f g p.totalDegree ≤ LinearMap.range Θ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, d, l, -, rfl⟩
      exact ⟨_, hΘgen x d l (Submodule.subset_span ⟨(x, d), rfl⟩)⟩
    exact hle hp
  let Θe := LinearEquiv.ofBijective Θ ⟨hΘinj, hΘsurj⟩
  let Φ := symmetricHarishChandraMap H σ ∘ₗ Θe.symm.toLinearMap
  have hΦ : Function.Bijective Φ := by
    refine bijective_of_symbol b hbs hall f g Φ (fun x => ξ_isHomogeneous b _)
      (fun w => ξ_isHomogeneous b _) hX fun x d l => ?_
    have hx : TensorAlgebra.ι ℂ x ^ d ∈ symmetricTensors (rootSubmodule H) :=
      Submodule.subset_span ⟨(x, d), rfl⟩
    have hsymm : Θe.symm (f x ^ d * (l.map g).prod) =
        ⟨TensorAlgebra.ι ℂ x ^ d, hx⟩ ⊗ₜ (l.map (SymmetricAlgebra.ι ℂ H)).prod :=
      Θe.symm_apply_eq.mpr (hΘgen x d l hx).symm
    have hΦx : Φ (f x ^ d * (l.map g).prod) = (twistedCommutator σ (x : L) ^ d)
        (cartanEnveloping H ((l.map (SymmetricAlgebra.ι ℂ H)).prod)) := by
      simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm,
        symmetricHarishChandraMap_tmul]
    obtain ⟨h1, h2⟩ := twistedCommutator_pow_symbol b hbs hall σ (x : L)
      (cartanEnveloping_prod_mem l) d
    rw [hΦx]
    refine ⟨h1, ?_⟩
    rw [h2, symbol_cartanEnveloping_prod, hf]
    rfl
  have hcomp : ⇑(symmetricHarishChandraMap H σ) = Φ ∘ Θe := by
    funext z
    simp [Φ]
  rw [hcomp]
  exact hΦ.comp Θe.bijective

end Concrete

/-- Mœglin–Waldspurger IX.1.5, Harish-Chandra's lemma: for a regular twist `σ` of a split
Cartan subalgebra `𝔥`, `σ` preserves `𝔮`, `D_⋆(σ) ≠ 0`, and
`Γ_σ : Sym(𝔮) ⊗ Sym(𝔥) → U(𝔤)` is a linear isomorphism. -/
theorem harishChandraMap_isomorphism : HarishChandraMapStatement.{v} := by
  intro L _ _ _ H hH σ hσ
  refine ⟨hσ.mapsTo_rootSubmodule, hσ.starDiscriminant_ne_zero hH, ?_⟩
  have hinj := hσ.sub_injective hH
  let τ := LinearEquiv.ofBijective _ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact symmetricHarishChandraMap_bijective_of_isCompl _ (rootSubmodule_isCompl hH) τ
    (fun x => rfl)

end Langlands.Stabilization.Local.Archimedean
