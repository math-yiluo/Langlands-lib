import Langlands.Algebra.HarishChandra.LeviComponentFacts
import Langlands.Representation.Archimedean.CentralWignerLemma
import Langlands.Representation.Archimedean.DolbeaultCasimirHomotopy
import Langlands.Representation.Archimedean.HermitianCentreDecompositionStatement
import Langlands.Representation.Archimedean.ComplexLinkedLanglandsQuotientDuality
import Langlands.Representation.Archimedean.EnvelopingInduction
import Langlands.Algebra.HarishChandra.RealWeightDecomposition
import Langlands.Algebra.EnvelopingMapInjective

/-!
# The `𝔨`-part of a central element of `U(𝔤)`

This file proves `HermitianCentreDecompositionStatement`. See `HermitianCentreDecomposition.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Algebra.UniversalEnveloping Langlands.Algebra.HarishChandra
open ComplexLinkedLanglandsQuotientDuality (tr tr_ι tr_mul tr_add tr_algebraMap)

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uι

namespace CentreKPart

/-! ### The principal anti-automorphism and the centre -/

section Transpose

variable {L : Type uL} [LieRing L] [LieAlgebra ℂ L]

theorem tr_smul (c : ℂ) (u : UniversalEnvelopingAlgebra ℂ L) : tr (c • u) = c • tr u := by
  simp only [tr, map_smul, MulOpposite.unop_smul]

theorem tr_zero : tr (0 : UniversalEnvelopingAlgebra ℂ L) = 0 := by
  simp only [tr, map_zero, MulOpposite.unop_zero]

theorem tr_neg (u : UniversalEnvelopingAlgebra ℂ L) : tr (-u) = -tr u := by
  simp only [tr, map_neg, MulOpposite.unop_neg]

theorem tr_tr (z : UniversalEnvelopingAlgebra ℂ L) : tr (tr z) = z := by
  induction z using InfinitesimalCharacter.envInduction with
  | algebraMap c => rw [tr_algebraMap, tr_algebraMap]
  | ι x => rw [tr_ι, tr_neg, tr_ι, neg_neg]
  | mul a b ha hb => rw [tr_mul, tr_mul, ha, hb]
  | add a b ha hb => rw [tr_add, tr_add, ha, hb]

end Transpose

end CentreKPart

namespace HermitianGrading

open CentreKPart

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L} (G : HermitianGrading P)

/-! ### The projections on members of the eigenspaces -/

theorem projPlus_of_mem_plus {X : L} (hX : X ∈ G.plus) : G.projPlus X = X := by
  rw [mem_plus_iff] at hX
  rw [projPlus_apply, hX, hX]
  module

theorem projZero_of_mem_plus {X : L} (hX : X ∈ G.plus) : G.projZero X = 0 := by
  rw [mem_plus_iff] at hX
  rw [projZero_apply, hX, hX, sub_self]

theorem projMinus_of_mem_plus {X : L} (hX : X ∈ G.plus) : G.projMinus X = 0 := by
  rw [mem_plus_iff] at hX
  rw [projMinus_apply, hX, hX, sub_self, smul_zero]

theorem projPlus_of_mem_kAlgebra {X : L} (hX : X ∈ P.kAlgebra) : G.projPlus X = 0 := by
  rw [projPlus_apply, (G.mem_kAlgebra_iff X).mp hX, lie_zero, add_zero, smul_zero]

theorem projPlus_of_mem_minus {Y : L} (hY : Y ∈ G.minus) : G.projPlus Y = 0 := by
  rw [mem_minus_iff] at hY
  rw [projPlus_apply, hY, lie_neg, hY, neg_neg, add_neg_cancel, smul_zero]

theorem projZero_ad (k : K) (X : L) : G.projZero (P.ad k X) = P.ad k (G.projZero X) := by
  simp only [projZero_apply, map_sub, P.ad_lie, G.ad_element]

/-- The projection `pr₊ : 𝔤 → 𝔭⁺`, with values in `𝔭⁺`. -/
def plusProj : L →ₗ[ℂ] G.plus :=
  LinearMap.codRestrict G.plus G.projPlus G.projPlus_mem_plus

/-- `𝔤 ≅ 𝔭⁻ × 𝔨 × 𝔭⁺`. -/
def gradedEquiv : L ≃ₗ[ℂ] G.minus × (P.kAlgebra × G.plus) where
  toFun X := (G.minusProj X, G.kProj X, G.plusProj X)
  map_add' X Y := by simp only [map_add, Prod.mk_add_mk]
  map_smul' c X := by simp only [map_smul, RingHom.id_apply, Prod.smul_mk]
  invFun p := (p.1 : L) + ((p.2.1 : L) + (p.2.2 : L))
  left_inv X := by
    change G.projMinus X + (G.projZero X + G.projPlus X) = X
    conv_rhs => rw [← G.projPlus_add_projZero_add_projMinus X]
    abel
  right_inv p := by
    obtain ⟨⟨y, hy⟩, ⟨x₀, hx₀⟩, ⟨x, hx⟩⟩ := p
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change G.projMinus (y + (x₀ + x)) = y
      rw [map_add, map_add, G.projMinus_of_mem_minus hy, G.projMinus_of_mem_kAlgebra hx₀,
        G.projMinus_of_mem_plus hx, add_zero, add_zero]
    · change G.projZero (y + (x₀ + x)) = x₀
      rw [map_add, map_add, G.projZero_of_mem_minus hy, G.projZero_of_mem_kAlgebra hx₀,
        G.projZero_of_mem_plus hx, zero_add, add_zero]
    · change G.projPlus (y + (x₀ + x)) = x
      rw [map_add, map_add, G.projPlus_of_mem_minus hy, G.projPlus_of_mem_kAlgebra hx₀,
        G.projPlus_of_mem_plus hx, zero_add, zero_add]

theorem gradedEquiv_symm_apply (p : G.minus × (P.kAlgebra × G.plus)) :
    G.gradedEquiv.symm p = (p.1 : L) + ((p.2.1 : L) + (p.2.2 : L)) :=
  rfl

/-- `𝔤` has a basis of eigenvectors of `ad H₀`, indexed by `Fin n`, whose eigenvalues are
integers `≥ −1` increasing along the index order. -/
theorem exists_monotone_eigenbasis [FiniteDimensional ℂ L] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ L) (wt : Fin n → ℤ), Monotone wt ∧
      (∀ a, -1 ≤ wt a) ∧ ∀ a, ⁅G.element, b a⁆ = (wt a : ℂ) • b a := by
  classical
  let B := ((Module.finBasis ℂ G.minus).prod ((Module.finBasis ℂ P.kAlgebra).prod
    (Module.finBasis ℂ G.plus))).map G.gradedEquiv.symm
  let wt₀ : Fin (Module.finrank ℂ G.minus) ⊕ (Fin (Module.finrank ℂ P.kAlgebra) ⊕
      Fin (Module.finrank ℂ G.plus)) → ℤ :=
    Sum.elim (fun _ => -1) (Sum.elim (fun _ => 0) (fun _ => 1))
  have hB : ∀ i, ⁅G.element, B i⁆ = (wt₀ i : ℂ) • B i := by
    rintro (j | j | j)
    · have h := (G.mem_minus_iff).mp (Module.finBasis ℂ G.minus j).2
      simp [B, wt₀, Module.Basis.prod_apply, gradedEquiv_symm_apply, h]
    · have h := (G.mem_kAlgebra_iff _).mp (Module.finBasis ℂ P.kAlgebra j).2
      simp [B, wt₀, Module.Basis.prod_apply, gradedEquiv_symm_apply, h]
    · have h := (G.mem_plus_iff).mp (Module.finBasis ℂ G.plus j).2
      simp [B, wt₀, Module.Basis.prod_apply, gradedEquiv_symm_apply, h]
  have hwt₀ : ∀ i, -1 ≤ wt₀ i := by
    rintro (j | j | j) <;> simp [wt₀]
  let eF := Fintype.equivFin (Fin (Module.finrank ℂ G.minus) ⊕
    (Fin (Module.finrank ℂ P.kAlgebra) ⊕ Fin (Module.finrank ℂ G.plus)))
  let w₁ : Fin (Fintype.card (Fin (Module.finrank ℂ G.minus) ⊕
    (Fin (Module.finrank ℂ P.kAlgebra) ⊕ Fin (Module.finrank ℂ G.plus)))) → ℤ :=
    fun a => wt₀ (eF.symm a)
  refine ⟨_, (B.reindex eF).reindex (Tuple.sort w₁).symm, w₁ ∘ Tuple.sort w₁,
    Tuple.monotone_sort w₁, fun a => hwt₀ _, fun a => ?_⟩
  simp only [Module.Basis.reindex_apply, Equiv.symm_symm, Function.comp_apply]
  exact hB _

/-! ### The left ideal `U(𝔤) 𝔭⁻` -/

theorem ι_mem_minusLeftIdeal {Y : L} (hY : Y ∈ G.minus) :
    UniversalEnvelopingAlgebra.ι ℂ Y ∈ G.minusLeftIdeal :=
  Submodule.subset_span ⟨Y, hY, rfl⟩

/-- For `X ∈ 𝔨`, `[ι(X), ·]` preserves `U(𝔤) 𝔭⁻`. -/
theorem commutator_mem_minusLeftIdeal {X : L} (hX : X ∈ P.kAlgebra)
    {x : UniversalEnvelopingAlgebra ℂ L} (hx : x ∈ G.minusLeftIdeal) :
    UniversalEnvelopingAlgebra.ι ℂ X * x - x * UniversalEnvelopingAlgebra.ι ℂ X ∈
      G.minusLeftIdeal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    rw [← commutatorMap_apply, commutatorMap_ι]
    exact G.ι_mem_minusLeftIdeal (G.lie_mem_minus hX hY)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul, add_sub_add_comm]
    exact add_mem hx hy
  | smul v x hx' hx =>
    rw [smul_eq_mul]
    have h : UniversalEnvelopingAlgebra.ι ℂ X * (v * x) - v * x * UniversalEnvelopingAlgebra.ι ℂ X =
        (UniversalEnvelopingAlgebra.ι ℂ X * v - v * UniversalEnvelopingAlgebra.ι ℂ X) * x +
          v * (UniversalEnvelopingAlgebra.ι ℂ X * x - x * UniversalEnvelopingAlgebra.ι ℂ X) := by
      noncomm_ring
    rw [h]
    exact add_mem (G.minusLeftIdeal.smul_mem _ hx') (G.minusLeftIdeal.smul_mem _ hx)

/-- `Ad(k)` preserves `U(𝔤) 𝔭⁻`. -/
theorem envelopingAd_mem_minusLeftIdeal (k : K) {x : UniversalEnvelopingAlgebra ℂ L}
    (hx : x ∈ G.minusLeftIdeal) : P.envelopingAd k x ∈ G.minusLeftIdeal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    rw [HarishChandraPair.envelopingAd, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact G.ι_mem_minusLeftIdeal (G.ad_mem_minus k hY)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul v x _ hx => rw [smul_eq_mul, map_mul]; exact G.minusLeftIdeal.smul_mem _ hx

end HermitianGrading

namespace HarishChandraPair

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  (P : HarishChandraPair K L)

@[simp]
theorem envelopingKInclusion_ι (X : P.kAlgebra) :
    P.envelopingKInclusion (UniversalEnvelopingAlgebra.ι ℂ X) =
      UniversalEnvelopingAlgebra.ι ℂ (X : L) := by
  rw [envelopingKInclusion, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

@[simp]
theorem envelopingAdK_ι (k : K) (X : P.kAlgebra) :
    P.envelopingAdK k (UniversalEnvelopingAlgebra.ι ℂ X) =
      UniversalEnvelopingAlgebra.ι ℂ (P.kAdLieHom k X) := by
  rw [envelopingAdK, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

theorem envelopingAd_envelopingKInclusion (k : K) (u : UniversalEnvelopingAlgebra ℂ P.kAlgebra) :
    P.envelopingAd k (P.envelopingKInclusion u) =
      P.envelopingKInclusion (P.envelopingAdK k u) := by
  induction u using InfinitesimalCharacter.envInduction with
  | algebraMap c => simp only [AlgHom.commutes]
  | ι x =>
    rw [envelopingKInclusion_ι, envelopingAdK_ι, envelopingKInclusion_ι, envelopingAd,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem envelopingKInclusion_injective [FiniteDimensional ℂ L] :
    Function.Injective P.envelopingKInclusion :=
  lift_comp_injective P.kAlgebra.incl Subtype.val_injective

end HarishChandraPair

namespace CentreKPart

variable {L : Type uL} [LieRing L] [LieAlgebra ℂ L]

/-- The span of the products `ι(b a) v` with `d a > 0` is a right ideal. -/
theorem mul_mem_realPositiveGeneratorSpan {I : Type*} (b : I → L) (d : I → ℝ)
    {x : UniversalEnvelopingAlgebra ℂ L} (hx : x ∈ realPositiveGeneratorSpan b d)
    (w : UniversalEnvelopingAlgebra ℂ L) : x * w ∈ realPositiveGeneratorSpan b d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, v, rfl⟩ := hx
    exact Submodule.subset_span ⟨a, ha, v * w, by rw [mul_assoc]⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

end CentreKPart

namespace HermitianGrading

open CentreKPart

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L} (G : HermitianGrading P)

local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ

/-! ### The weight decomposition for the line `ℂ H₀` -/

/-- The line `ℂ H₀`, a commutative Lie subalgebra of `𝔤`. -/
def gradingLine : LieSubalgebra ℂ L :=
  { Submodule.span ℂ {G.element} with
    lie_mem' := by
      intro x y hx hy
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      exact (Submodule.span ℂ {G.element}).zero_mem }

theorem mem_gradingLine {x : L} : x ∈ G.gradingLine ↔ ∃ t : ℂ, t • G.element = x :=
  Submodule.mem_span_singleton

/-- `−H₀` as an element of the line `ℂ H₀`. -/
def negElement : G.gradingLine :=
  ⟨-G.element, neg_mem ((G.mem_gradingLine).mpr ⟨1, one_smul ℂ _⟩)⟩

section Decomposition

variable {n : ℕ} (b : Module.Basis (Fin n) ℂ L) (wt : Fin n → ℤ)
  (hb : ∀ a, ⁅G.element, b a⁆ = (wt a : ℂ) • b a)

/-- The weight of the basis vector `b a` for the line `ℂ H₀`: `h ↦` the `a`-th coordinate of
`[h, b a]`. -/
def lineWeight (a : Fin n) (h : G.gradingLine) : ℂ :=
  b.coord a ⁅(h : L), b a⁆

include hb in
theorem lie_basis_eq_lineWeight_smul (a : Fin n) (h : G.gradingLine) :
    ⁅(h : L), b a⁆ = G.lineWeight b a h • b a := by
  obtain ⟨t, ht⟩ := (G.mem_gradingLine).mp h.2
  rw [lineWeight, ← ht, smul_lie, hb, smul_smul, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

include hb in
theorem realWeight_negElement (a : Fin n) :
    realWeight (G.lineWeight b) G.negElement a = -(wt a : ℝ) := by
  simp only [realWeight, lineWeight, negElement, neg_lie, hb, map_neg, map_smul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, Complex.neg_re, Complex.intCast_re]

include hb in
theorem antitone_realWeight (hmono : Monotone wt) :
    Antitone (realWeight (G.lineWeight b) G.negElement) := by
  intro a a' haa'
  rw [G.realWeight_negElement b wt hb, G.realWeight_negElement b wt hb]
  exact neg_le_neg (Int.cast_le.mpr (hmono haa'))

include hb in
theorem coord_lie_element (a : Fin n) (Y : L) :
    b.coord a ⁅G.element, Y⁆ = (wt a : ℂ) * b.coord a Y := by
  have h : (b.coord a).comp (LieAlgebra.ad ℂ L G.element) = (wt a : ℂ) • b.coord a := by
    refine b.ext fun c => ?_
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, hb, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul]
    by_cases hc : c = a
    · rw [hc]
    · simp [hc]
  have := LinearMap.congr_fun h Y
  simpa only [LinearMap.comp_apply, LieAlgebra.ad_apply, LinearMap.smul_apply,
    smul_eq_mul] using this

include hb in
theorem coord_eq_zero_of_mem_minus {Y : L} (hY : Y ∈ G.minus) (a : Fin n) (ha : wt a ≠ -1) :
    b.coord a Y = 0 := by
  have h := G.coord_lie_element b wt hb a Y
  rw [(G.mem_minus_iff).mp hY, map_neg] at h
  have h2 : ((wt a : ℂ) + 1) * b.coord a Y = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast eq_neg_of_add_eq_zero_left h3) ha
  · exact h3

include hb in
theorem coord_eq_zero_of_mem_kAlgebra {X : L} (hX : X ∈ P.kAlgebra) (a : Fin n) (ha : wt a ≠ 0) :
    b.coord a X = 0 := by
  have h := G.coord_lie_element b wt hb a X
  rw [(G.mem_kAlgebra_iff X).mp hX, map_zero] at h
  rcases mul_eq_zero.mp h.symm with h3 | h3
  · exact absurd (by exact_mod_cast h3) ha
  · exact h3

include hb in
theorem mem_minus_of_realWeight_pos (hge : ∀ a, -1 ≤ wt a) (a : Fin n)
    (ha : 0 < realWeight (G.lineWeight b) G.negElement a) : b a ∈ G.minus := by
  rw [G.realWeight_negElement b wt hb] at ha
  have h1 : wt a < 0 := by exact_mod_cast neg_pos.mp ha
  have h2 : wt a = -1 := by have := hge a; omega
  rw [G.mem_minus_iff, hb, h2, Int.cast_neg, Int.cast_one, neg_one_smul]

include hb in
theorem mem_kAlgebra_of_realWeight_eq_zero (a : Fin n)
    (ha : realWeight (G.lineWeight b) G.negElement a = 0) : b a ∈ P.kAlgebra := by
  rw [G.realWeight_negElement b wt hb, neg_eq_zero] at ha
  have h : wt a = 0 := by exact_mod_cast ha
  rw [G.mem_kAlgebra_iff, hb, h, Int.cast_zero, zero_smul]

local notation "Pos" => realPositiveGeneratorSpan b (realWeight (G.lineWeight b) G.negElement)
local notation "Zer" => realZeroGeneratorSubalgebra b (realWeight (G.lineWeight b) G.negElement)

include hb in
theorem ι_mul_mem_pos {Y : L} (hY : Y ∈ G.minus) (v : UniversalEnvelopingAlgebra ℂ L) :
    ιU Y * v ∈ Pos := by
  rw [← b.sum_repr Y, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [map_smul, smul_mul_assoc]
  by_cases ha : wt a = -1
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨a, ?_, v, rfl⟩
    rw [G.realWeight_negElement b wt hb, ha]
    norm_num
  · rw [← Module.Basis.coord_apply, G.coord_eq_zero_of_mem_minus b wt hb hY a ha, zero_smul]
    exact zero_mem _

include hb in
theorem ι_mem_zer {X : L} (hX : X ∈ P.kAlgebra) : ιU X ∈ Zer := by
  rw [← b.sum_repr X, map_sum]
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [map_smul]
  by_cases ha : wt a = 0
  · refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    refine ⟨a, ?_, rfl⟩
    rw [G.realWeight_negElement b wt hb, ha]
    simp
  · rw [← Module.Basis.coord_apply, G.coord_eq_zero_of_mem_kAlgebra b wt hb hX a ha, zero_smul]
    exact zero_mem _

include hb in
theorem tr_mem_pos_of_mem_minusLeftIdeal {x : UniversalEnvelopingAlgebra ℂ L}
    (hx : x ∈ G.minusLeftIdeal) : tr x ∈ Pos := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    rw [tr_ι]
    exact neg_mem (by simpa only [mul_one] using G.ι_mul_mem_pos b wt hb hY 1)
  | zero => rw [tr_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [tr_add]; exact add_mem hx hy
  | smul v x _ hx =>
    rw [smul_eq_mul, tr_mul]
    exact mul_mem_realPositiveGeneratorSpan _ _ hx _

include hb in
theorem tr_envelopingKInclusion_mem_zer (u : UniversalEnvelopingAlgebra ℂ P.kAlgebra) :
    tr (P.envelopingKInclusion u) ∈ Zer := by
  induction u using InfinitesimalCharacter.envInduction with
  | algebraMap c => rw [AlgHom.commutes, tr_algebraMap]; exact Subalgebra.algebraMap_mem _ c
  | ι x =>
    rw [HarishChandraPair.envelopingKInclusion_ι, tr_ι]
    exact neg_mem (G.ι_mem_zer b wt hb x.2)
  | mul u v hu hv => rw [map_mul, tr_mul]; exact mul_mem hv hu
  | add u v hu hv => rw [map_add, tr_add]; exact add_mem hu hv

include hb in
theorem tr_mem_minusLeftIdeal_of_mem_pos (hge : ∀ a, -1 ≤ wt a)
    {x : UniversalEnvelopingAlgebra ℂ L} (hx : x ∈ Pos) : tr x ∈ G.minusLeftIdeal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, v, rfl⟩ := hx
    rw [tr_mul, tr_ι, mul_neg, ← neg_mul, ← smul_eq_mul]
    exact G.minusLeftIdeal.smul_mem _
      (G.ι_mem_minusLeftIdeal (G.mem_minus_of_realWeight_pos b wt hb hge a ha))
  | zero => rw [tr_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [tr_add]; exact add_mem hx hy
  | smul c x _ hx => rw [tr_smul]; exact Submodule.smul_of_tower_mem _ c hx

include hb in
theorem tr_mem_range_of_mem_zer {x : UniversalEnvelopingAlgebra ℂ L} (hx : x ∈ Zer) :
    tr x ∈ P.envelopingKInclusion.range := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine P.envelopingKInclusion.mem_range.mpr ⟨-ιU (⟨b a, G.mem_kAlgebra_of_realWeight_eq_zero b wt hb a ha⟩ :
      P.kAlgebra), ?_⟩
    rw [map_neg, HarishChandraPair.envelopingKInclusion_ι, tr_ι]
  | algebraMap c => rw [tr_algebraMap]; exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => rw [tr_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [tr_mul]; exact mul_mem hy hx

end Decomposition

/-! ### Existence and uniqueness of the `𝔨`-part -/

/-- An element of `U(𝔨)` whose image lies in `U(𝔤) 𝔭⁻` is zero. -/
theorem eq_zero_of_envelopingKInclusion_mem [FiniteDimensional ℂ L]
    {u : UniversalEnvelopingAlgebra ℂ P.kAlgebra}
    (hu : P.envelopingKInclusion u ∈ G.minusLeftIdeal) : u = 0 := by
  obtain ⟨n, b, wt, hmono, hge, hb⟩ := G.exists_monotone_eigenbasis
  have hdisj := disjoint_real_of_antitone b (G.lineWeight b)
    (G.lie_basis_eq_lineWeight_smul b wt hb) G.negElement (G.antitone_realWeight b wt hb hmono)
  have h0 : tr (P.envelopingKInclusion u) = 0 :=
    Submodule.disjoint_def.mp hdisj _ (G.tr_mem_pos_of_mem_minusLeftIdeal b wt hb hu)
      (G.tr_envelopingKInclusion_mem_zer b wt hb u)
  apply P.envelopingKInclusion_injective
  rw [map_zero, ← tr_tr (P.envelopingKInclusion u), h0, tr_zero]

/-- Every central element `z` of `U(𝔤)` is congruent modulo `U(𝔤) 𝔭⁻` to an element of the
image of `U(𝔨)`. -/
theorem exists_sub_envelopingKInclusion_mem [FiniteDimensional ℂ L]
    {z : UniversalEnvelopingAlgebra ℂ L}
    (hz : z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) :
    ∃ u, z - P.envelopingKInclusion u ∈ G.minusLeftIdeal := by
  obtain ⟨n, b, wt, hmono, hge, hb⟩ := G.exists_monotone_eigenbasis
  have hs := mem_sup_of_commute_of_antitone b (G.lineWeight b)
    (G.lie_basis_eq_lineWeight_smul b wt hb) G.negElement (G.antitone_realWeight b wt hb hmono)
    (tr z) (fun h => by
      rw [commutatorMap_apply, sub_eq_zero]
      exact Subalgebra.mem_center_iff.mp (tr_mem_envelopingCenter hz) _)
  obtain ⟨p, hp, w, hw, hpw⟩ := Submodule.mem_sup.mp hs
  obtain ⟨u, hu⟩ := P.envelopingKInclusion.mem_range.mp (G.tr_mem_range_of_mem_zer b wt hb hw)
  refine ⟨u, ?_⟩
  have hz' : z = tr p + tr w := by rw [← tr_add, hpw, tr_tr]
  rw [hu, hz', add_sub_cancel_right]
  exact G.tr_mem_minusLeftIdeal_of_mem_pos b wt hb hge hp

/-- Every `Ad(K)`-fixed central element of `U(𝔤)` has a `𝔨`-part. -/
theorem exists_isCentreKPart [FiniteDimensional ℂ L] {z : UniversalEnvelopingAlgebra ℂ L}
    (hz : z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L))
    (hK : ∀ k : K, P.envelopingAd k z = z) :
    ∃ u, G.IsCentreKPart z u := by
  obtain ⟨u, hu⟩ := G.exists_sub_envelopingKInclusion_mem hz
  refine ⟨u, mem_center_of_commute_ι fun X => ?_, fun k => ?_, hu⟩
  · rw [← sub_eq_zero]
    apply G.eq_zero_of_envelopingKInclusion_mem
    have hc := Subalgebra.mem_center_iff.mp hz (ιU (X : L))
    have h : P.envelopingKInclusion (ιU X * u - u * ιU X) =
        -(ιU (X : L) * (z - P.envelopingKInclusion u) -
          (z - P.envelopingKInclusion u) * ιU (X : L)) := by
      rw [map_sub, map_mul, map_mul, HarishChandraPair.envelopingKInclusion_ι, mul_sub, sub_mul,
        hc]
      noncomm_ring
    rw [h]
    exact neg_mem (G.commutator_mem_minusLeftIdeal X.2 hu)
  · rw [← sub_eq_zero]
    apply G.eq_zero_of_envelopingKInclusion_mem
    have h : P.envelopingKInclusion (P.envelopingAdK k u - u) =
        (z - P.envelopingKInclusion u) - P.envelopingAd k (z - P.envelopingKInclusion u) := by
      rw [map_sub (P.envelopingAd k), hK k, P.envelopingAd_envelopingKInclusion, map_sub]
      abel
    rw [h]
    exact sub_mem hu (G.envelopingAd_mem_minusLeftIdeal k hu)

/-! ### The Casimir element -/

section Casimir

variable {ι : Type uι} [Fintype ι] {a b : ι → L}

/-- `(u, w) ↦ ι(u) ι(w) ∈ U(𝔤)`. -/
def envelopingMulBilin : L →ₗ[ℂ] L →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ L :=
  (LinearMap.mul ℂ (UniversalEnvelopingAlgebra ℂ L)).compl₁₂
    (UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ _).toLinearMap
    (UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ _).toLinearMap

omit G in
@[simp]
theorem envelopingMulBilin_apply (u w : L) : envelopingMulBilin u w = ιU u * ιU w :=
  rfl

/-- `(u, w) ↦ ι(pr₀ u) ι(pr₀ w) ∈ U(𝔨)`. -/
def kMulBilin : L →ₗ[ℂ] L →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ P.kAlgebra :=
  (LinearMap.mul ℂ (UniversalEnvelopingAlgebra ℂ P.kAlgebra)).compl₁₂
    ((UniversalEnvelopingAlgebra.ι ℂ : P.kAlgebra →ₗ⁅ℂ⁆ _).toLinearMap ∘ₗ G.kProj)
    ((UniversalEnvelopingAlgebra.ι ℂ : P.kAlgebra →ₗ⁅ℂ⁆ _).toLinearMap ∘ₗ G.kProj)

@[simp]
theorem kMulBilin_apply (u w : L) : G.kMulBilin u w = ιU (G.kProj u) * ιU (G.kProj w) :=
  rfl

/-- `Ω_𝔨 − Z` is central in `U(𝔨)`. -/
theorem casimirKPart_mem_center
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0) :
    G.casimirKPart a b ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ P.kAlgebra) := by
  apply mem_center_of_commute_ι
  intro X
  rw [← sub_eq_zero]
  have hZ : ⁅X, G.casimirBracket a b⁆ = 0 := by
    have h := sum_bilin_lie_add_eq_zero hinv
      ((lieBracketBilin L).compl₁₂ G.projPlus G.projMinus) (X : L)
    simp only [LinearMap.compl₁₂_apply, lieBracketBilin_apply,
      G.projPlus_lie_of_mem_kAlgebra X.2, G.projMinus_lie_of_mem_kAlgebra X.2] at h
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, coe_casimirBracket, lie_sum]
    refine (Finset.sum_congr rfl fun i _ => leibniz_lie _ _ _).trans ?_
    rw [h]
    rfl
  have hk : ∀ u, G.kProj ⁅(X : L), u⁆ = ⁅X, G.kProj u⁆ := fun u =>
    Subtype.ext (by
      rw [LieSubalgebra.coe_bracket]
      exact G.projZero_lie_of_mem_kAlgebra X.2 u)
  have hΩ : ιU X * G.kCasimir a b - G.kCasimir a b * ιU X = 0 := by
    have h := sum_bilin_lie_add_eq_zero hinv G.kMulBilin (X : L)
    simp only [kMulBilin_apply, hk, ← commutatorMap_ι, commutatorMap_apply, kProj_apply_eq_kFamily] at h
    rw [kCasimir, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    noncomm_ring
  have hZ' : ιU X * ιU (G.casimirBracket a b) - ιU (G.casimirBracket a b) * ιU X = 0 := by
    rw [← commutatorMap_apply, commutatorMap_ι, hZ, map_zero]
  rw [casimirKPart]
  calc _ = (ιU X * G.kCasimir a b - G.kCasimir a b * ιU X) -
        (ιU X * ιU (G.casimirBracket a b) - ιU (G.casimirBracket a b) * ιU X) := by
        noncomm_ring
    _ = 0 := by rw [hΩ, hZ', sub_zero]

/-- `Ω_𝔨 − Z` is fixed by `K`. -/
theorem envelopingAdK_casimirKPart
    (hK : ∀ k : K, ∑ i, P.ad k (a i) ⊗ₜ[ℂ] P.ad k (b i) = ∑ i, a i ⊗ₜ[ℂ] b i) (k : K) :
    P.envelopingAdK k (G.casimirKPart a b) = G.casimirKPart a b := by
  have hk : ∀ u, P.kAdLieHom k (G.kProj u) = G.kProj (P.ad k u) := fun u =>
    Subtype.ext (by
      rw [HarishChandraPair.coe_kAdLieHom_apply]
      exact (G.projZero_ad k u).symm)
  have hZ : P.kAdLieHom k (G.casimirBracket a b) = G.casimirBracket a b := by
    have h := sum_bilin_ad_eq P.ad hK ((lieBracketBilin L).compl₁₂ G.projPlus G.projMinus) k
    apply Subtype.ext
    rw [HarishChandraPair.coe_kAdLieHom_apply, coe_casimirBracket, map_sum]
    simp only [P.ad_lie, ← G.projPlus_ad, ← G.projMinus_ad]
    simpa only [LinearMap.compl₁₂_apply, lieBracketBilin_apply] using h
  have h1 := sum_bilin_ad_eq P.ad hK G.kMulBilin k
  simp only [kMulBilin_apply] at h1
  rw [casimirKPart, kCasimir, map_sub, map_sum, HarishChandraPair.envelopingAdK_ι, hZ]
  simp only [map_mul, HarishChandraPair.envelopingAdK_ι, ← kProj_apply_eq_kFamily, hk]
  rw [h1]

/-- `Ω − (Ω_𝔨 − Z) ∈ U(𝔤) 𝔭⁻`. -/
theorem casimirElement_sub_mem_minusLeftIdeal
    (hsym : ∑ i, a i ⊗ₜ[ℂ] b i = ∑ i, b i ⊗ₜ[ℂ] a i)
    (hinv : ∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0) :
    casimirElement a b - P.envelopingKInclusion (G.casimirKPart a b) ∈ G.minusLeftIdeal := by
  have V1 := G.sum_bilin_eq_zero_of_eigen hinv envelopingMulBilin G.projPlus G.projZero 1 0
    G.projPlus_lie_element G.projZero_lie_element (by norm_num)
  have V2 := G.sum_bilin_eq_zero_of_eigen hinv envelopingMulBilin G.projMinus G.projZero (-1) 0
    G.projMinus_lie_element G.projZero_lie_element (by norm_num)
  have V3 := G.sum_bilin_eq_zero_of_eigen hinv envelopingMulBilin G.projPlus G.projPlus 1 1
    G.projPlus_lie_element G.projPlus_lie_element (by norm_num)
  have V4 := G.sum_bilin_eq_zero_of_eigen hinv envelopingMulBilin G.projZero G.projPlus 0 1
    G.projZero_lie_element G.projPlus_lie_element (by norm_num)
  have S := sum_bilin_eq_of_tensor_symm hsym
    (((lieBracketBilin L).compl₁₂ G.projMinus G.projPlus).compr₂
      (UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ _).toLinearMap)
  simp only [envelopingMulBilin_apply] at V1 V2 V3 V4
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, lieBracketBilin_apply,
    LieHom.coe_toLinearMap] at S
  have key : ∀ i, ιU (a i) * ιU (b i) =
      (ιU (a i) * ιU (G.projMinus (b i)) + ιU (G.projPlus (b i)) * ιU (G.projMinus (a i))) +
        (ιU (G.projPlus (a i)) * ιU (G.projZero (b i)) +
          ιU (G.projMinus (a i)) * ιU (G.projZero (b i)) +
          ιU (G.projPlus (a i)) * ιU (G.projPlus (b i)) +
          ιU (G.projZero (a i)) * ιU (G.projPlus (b i))) +
        ιU (G.projZero (a i)) * ιU (G.projZero (b i)) +
        ιU ⁅G.projMinus (a i), G.projPlus (b i)⁆ := by
    intro i
    have ha := congrArg ιU (G.projPlus_add_projZero_add_projMinus (a i))
    have hb := congrArg ιU (G.projPlus_add_projZero_add_projMinus (b i))
    rw [map_add, map_add] at ha hb
    rw [← commutatorMap_ι, commutatorMap_apply, ← ha, ← hb]
    noncomm_ring
  have hincl : P.envelopingKInclusion (G.casimirKPart a b) =
      ∑ i, ιU (G.projZero (a i)) * ιU (G.projZero (b i)) -
        ∑ i, ιU ⁅G.projPlus (a i), G.projMinus (b i)⁆ := by
    rw [casimirKPart, kCasimir, map_sub, map_sum, HarishChandraPair.envelopingKInclusion_ι,
      coe_casimirBracket, map_sum]
    simp only [map_mul, HarishChandraPair.envelopingKInclusion_ι, coe_kFamily]
  have hS : ∑ i, ιU ⁅G.projMinus (a i), G.projPlus (b i)⁆ =
      -∑ i, ιU ⁅G.projPlus (a i), G.projMinus (b i)⁆ := by
    rw [S, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← lie_skew, map_neg]
  have hdecomp : casimirElement a b - P.envelopingKInclusion (G.casimirKPart a b) =
      ∑ i, (ιU (a i) * ιU (G.projMinus (b i)) +
        ιU (G.projPlus (b i)) * ιU (G.projMinus (a i))) := by
    rw [hincl, casimirElement, Finset.sum_congr rfl fun i _ => key i]
    simp only [Finset.sum_add_distrib, V1, V2, V3, V4, hS]
    abel
  rw [hdecomp]
  refine Submodule.sum_mem _ fun i _ => add_mem ?_ ?_
  · exact G.minusLeftIdeal.smul_mem (ιU (a i)) (G.ι_mem_minusLeftIdeal (G.projMinus_mem_minus _))
  · exact G.minusLeftIdeal.smul_mem _ (G.ι_mem_minusLeftIdeal (G.projMinus_mem_minus _))

end Casimir

end HermitianGrading

open HermitianGrading in
/-- **The `𝔨`-part of a central element.** -/
theorem hermitianCentreDecomposition : HermitianCentreDecompositionStatement := by
  intro K _ L _ _ _ P G
  refine ⟨fun z hz hK => G.exists_isCentreKPart hz hK, fun {ι} _ {a b} hsym hinv hK => ?_⟩
  exact ⟨G.casimirKPart_mem_center hinv, fun k => G.envelopingAdK_casimirKPart hK k,
    G.casimirElement_sub_mem_minusLeftIdeal hsym hinv⟩

end Langlands.Archimedean
