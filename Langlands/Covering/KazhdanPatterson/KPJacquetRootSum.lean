import Langlands.Covering.KazhdanPatterson.KPJacquetStarTranslate
import Langlands.BaseChange.OrdinaryWeylDifferential

/-! # Reindexing and factoring the Jacquet root sum -/

namespace Langlands.KazhdanPatterson.JacquetStar

open GeneralLinear (BlockShape scalar)
open JacquetLanglands (IsRegularSemisimple)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (B : BlockShape r)

/-- The tuples of block roots of a fixed tuple of powers. -/
abbrev Roots (n : ℕ) (x : B.Levi F) := ∀ i, {t : GeneralLinear (B.size i) F // t ^ n = x i ^ n}

/-- Forget the equations on the block roots. -/
def tuple {x : B.Levi F} (t : Roots B n x) : B.Levi F := fun i => (t i).val

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem tuple_pow {x : B.Levi F} (t : Roots B n x) : tuple B t ^ n = x ^ n :=
  funext fun i => (t i).property

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem translate_pow (a : Fin B.length → Fˣ) (j n : ℕ) (x : B.Levi F) :
    let z := B.blockScalarLevi F a
    (z ^ j * x) ^ n = (z ^ n) ^ j * x ^ n := by
  intro z
  have h : Commute z x := B.blockScalarLevi_commute F a x
  rw [(h.pow_left j).mul_pow, pow_right_comm]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Once every ambient root lies in the Levi, translation embeds the original
block roots bijectively into the ambient root fiber. -/
theorem sum_roots (a : Fin B.length → Fˣ) (j n : ℕ) (x : B.Levi F) :
    let z := B.blockScalarLevi F a
    let y := B.leviEmbedding F (z ^ j * x)
    (∀ g : GeneralLinear r F, g ^ n = y ^ n → ∃ u : B.Levi F, B.leviEmbedding F u = g) →
    ∀ f : GeneralLinear r F → ℂ, (∑ᶠ (g : GeneralLinear r F) (_ : g ^ n = y ^ n), f g) =
      ∑ᶠ t : Roots B n x, f (B.leviEmbedding F (z ^ j * tuple B t)) := by
  intro z y h f
  let e : Roots B n x → {g : GeneralLinear r F // g ^ n = y ^ n} := fun t =>
    ⟨B.leviEmbedding F (z ^ j * tuple B t), by
      simp only [y, z, ← map_pow (B.leviEmbedding F), translate_pow, tuple_pow]⟩
  rw [← finsum_subtype_eq_finsum_cond]
  symm
  refine finsum_comp (g := fun t => f t.val) e ?_
  constructor
  · intro s t he
    have ht : tuple B s = tuple B t := mul_left_cancel
      (B.leviEmbedding_injective F (congrArg Subtype.val he))
    exact funext fun i => Subtype.ext (congrFun ht i)
  · intro g
    obtain ⟨u, hu⟩ := h g.val g.property
    let v := (z ^ j)⁻¹ * u
    have hv : z ^ j * v = u := mul_inv_cancel_left _ _
    have hp : (z ^ j * v) ^ n = (z ^ j * x) ^ n := by
      apply B.leviEmbedding_injective F
      rw [map_pow, map_pow, hv, hu]
      exact g.property
    rw [translate_pow, translate_pow] at hp
    have he : v ^ n = x ^ n := mul_left_cancel hp
    refine ⟨fun i => ⟨v i, congrFun he i⟩, Subtype.ext ?_⟩
    exact (congrArg (B.leviEmbedding F) hv).trans hu

theorem delta_ne_zero {g : GeneralLinear r F} (hg : IsRegularSemisimple g) :
    (kpWeylDiscriminantFactor g : ℂ) ≠ 0 := by
  have h := BaseChange.det_ordinaryWeylDifferential g hg
  have hd : BaseChange.weylDiscriminant g ≠ 0 := h.2 ▸ h.1.ne_zero
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    ((LocalField.residueNormalizedAbsoluteValue F).pos hd)).ne'

variable (hn : (n : F) ≠ 0)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The common root trace with an arbitrary function on the linear Levi. -/
noncomputable def traceSum (x : B.Levi F) (d : B.Levi F → ℂ) : ℂ :=
  (∏ i, (kpWeylDiscriminantFactor (x i ^ n) : ℂ))⁻¹ *
    ∑ᶠ t : Roots B n x, (∏ i, (kpWeylDiscriminantFactor (t i).val : ℂ)) * d (tuple B t) *
      (ε.val (∏ i, kpTwistedStarLiftRatio hn (K (B.size i)) H c (x i) (t i).val) : ℂ)

/-- An external product turns the common root trace into a product of the
normalized block traces, with the lift constant still omitted. -/
theorem traceSum_external (x : B.Levi F)
    [∀ i, Fintype {t : GeneralLinear (B.size i) F // t ^ n = x i ^ n}]
    (τ : ∀ i, SmoothRep.{0, 0, 0} ℂ (GeneralLinear (B.size i) F)) :
    traceSum B hn K H c ε x (fun t => ∏ i, kpLinearCharacter (τ i) (t i)) =
      ∏ i, kpLinearRootTrace hn (K (B.size i)) H c ε (τ i) (x i) := by
  classical
  simp only [traceSum, kpLinearRootTrace, ← finsum_subtype_eq_finsum_cond,
    finsum_eq_sum_of_fintype, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [Fintype.prod_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [map_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (map_prod (Units.coeHom ℂ) _ _)

attribute [local instance] trivialCoefficientAction

/-- The ambient equation expressed on the Levi after cancellation of the
half modulus. The hypothesis on the linear values already includes their
Weyl factor. -/
theorem compare (x : B.Levi F) (hx : ∀ i, IsRegularSemisimple (x i ^ n))
    (a : Fin B.length → Fˣ) (j : ℕ) (d : B.Levi F → ℂ) (q b : ℂ)
    (f : GeneralLinear r F → ℂ) (M : ℂˣ) :
    let z := B.blockScalarLevi F a
    let y := B.leviEmbedding F (z ^ j * x)
    let g := fun t : Roots B n x => B.leviEmbedding F (z ^ j * tuple B t)
    (∀ v : GeneralLinear r F, v ^ n = y ^ n → ∃ u : B.Levi F, B.leviEmbedding F u = v) →
    (kpWeylDiscriminantFactor (y ^ n) : ℂ) * (M : ℂ) =
      (∏ i, (kpWeylDiscriminantFactor (x i ^ n) : ℂ)) →
    (∀ t, (kpWeylDiscriminantFactor (g t) : ℂ) * f (g t) =
      (∏ i, (kpWeylDiscriminantFactor (t i).val : ℂ)) * (q * d (tuple B t))) →
    (∀ t, kpTwistedStarLiftRatio hn (K r) H c y (g t) =
      ∏ i, kpTwistedStarLiftRatio hn (K (B.size i)) H c (x i) (t i).val) →
    (kpWeylDiscriminantFactor (y ^ n) : ℂ) * b = (kpCharacterLiftConstant F r n c : ℂ)⁻¹ *
      (∑ᶠ (v : GeneralLinear r F) (_ : v ^ n = y ^ n),
        (kpWeylDiscriminantFactor v : ℂ) * f v * (ε.val (kpTwistedStarLiftRatio hn (K r) H c y v) : ℂ)) →
    ((M⁻¹ : ℂˣ) : ℂ) * b = q * ((kpCharacterLiftConstant F r n c : ℂ)⁻¹ *
      traceSum B hn K H c ε x d) := by
  intro z y g hroots hM hf hr he
  have hD : (∏ i, (kpWeylDiscriminantFactor (x i ^ n) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => delta_ne_zero (hx i)
  rw [sum_roots B a j n x hroots] at he
  let w := fun t : Roots B n x => (∏ i, (kpWeylDiscriminantFactor (t i).val : ℂ)) *
    d (tuple B t) * (ε.val (∏ i, kpTwistedStarLiftRatio hn (K (B.size i)) H c (x i) (t i).val) : ℂ)
  have he' : (kpWeylDiscriminantFactor (y ^ n) : ℂ) * b =
      (kpCharacterLiftConstant F r n c : ℂ)⁻¹ * (q * ∑ᶠ t, w t) := by
    rw [he, mul_finsum w]
    congr 1
    apply congrArg finsum
    funext t
    rw [hf t, hr t]
    unfold w
    ring
  apply mul_left_cancel₀ hD
  rw [← hM, ← mul_assoc, mul_assoc (kpWeylDiscriminantFactor (y ^ n) : ℂ),
    Units.mul_inv, mul_one, he', hM]
  change _ = _ * (q * (_ * (_ * ∑ᶠ t, w t)))
  generalize (∏ i, (kpWeylDiscriminantFactor (x i ^ n) : ℂ)) = D at *
  field_simp

end Langlands.KazhdanPatterson.JacquetStar
