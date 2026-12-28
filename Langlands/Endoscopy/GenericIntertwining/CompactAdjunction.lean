import Langlands.Endoscopy.GenericIntertwining.RadicalExchange
import Langlands.Endoscopy.GenericIntertwining.GalleryAdjunction
import Langlands.Endoscopy.GenericIntertwining.UnramifiedAction
import Langlands.Endoscopy.GenericIntertwining.WhittakerGerm

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining
open Aubert.General SameLeviFamily

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M K : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ M V}
    {ι : Type*} [Fintype ι] {A : M →* Multiplicative (ι → ℤ)} {q : ℝ}

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [TopologicalSpace G] in
theorem reflected_character (d : ι → ℂ) (hd : ∀ i, conj (d i) = d i) (z : ℂ) (m : M) :
    conj (unramifiedCharacter A q (fun i => d i * z) m : ℂ) *
      (unramifiedCharacter A q (fun i => d i * (-conj z)) m : ℂ) = 1 := by
  simp only [unramifiedCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0,
    ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_neg, map_sum, map_intCast,
    Complex.conj_ofReal, hd, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg,
    neg_add_cancel, Complex.exp_zero]

omit [LocallyCompactSpace G] in
theorem LeviParabolic.HeightData.open_character (h : P.HeightData K A) (s : ι → ℂ) :
    IsOpen ((unramifiedCharacter A q s).ker : Set M) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine Filter.mem_of_superset ((h.isOpen.preimage (continuous_subtype_val (p := (· ∈ M)))).mem_nhds
    (show ((1 : M) : G) ∈ K from K.one_mem)) ?_
  intro m hm
  have e := h.trivial ⟨m, P.split.levi_le m.2⟩ hm
  change A (P.split.projection ⟨m, P.split.levi_le m.2⟩) = 1 at e
  rw [P.split.projection_levi] at e
  change unramifiedCharacter A q s m = 1
  ext
  simp [unramifiedCharacter, e]

namespace LeviParabolic.FlatPicture
variable {τ : ℂ → Representation ℂ M V}

theorem eval_fiber (X : P.FlatPicture K τ) (z : ℂ) (f : P.toParabolic.sections (τ 0))
    {k : G} (hk : k ∈ K) :
    P.toParabolic.eval _ (X.fiber z f) k = P.toParabolic.eval _ f k := by
  have e := X.flat f z 0 k hk
  simpa only [X.fiber_at_zero] using e

theorem eval_operator (X : P.FlatPicture K τ) (Y : Q.FlatPicture K τ)
    (J : ∀ z, (P.toParabolic.ind (τ z)).IntertwiningMap (Q.toParabolic.ind (τ z)))
    (z : ℂ) (f : P.toParabolic.sections (τ 0)) {k : G} (hk : k ∈ K) :
    Q.toParabolic.eval _ (X.operator Y J z f) k =
      Q.toParabolic.eval _ (J z (X.fiber z f)) k := by
  rw [← Y.eval_fiber z _ hk]
  change Q.toParabolic.eval _ (Y.fiber z ((Y.fiber z).symm (J z (X.fiber z f)))) k = _
  rw [LinearEquiv.apply_symm_apply]

end LeviParabolic.FlatPicture

variable [MeasurableSpace G]

/-- A witness of simultaneous absolute convergence with measured radical
coordinates on both sides. The maps themselves are specified in advance. -/
inductive PairedIntegrals (K : Subgroup G) (P Q : LeviParabolic M)
    (τ τ' : Representation ℂ M V)
    (J : (P.toParabolic.ind τ).IntertwiningMap (Q.toParabolic.ind τ))
    (J' : (Q.toParabolic.ind τ').IntertwiningMap (P.toParabolic.ind τ')) : Prop where
  | of_exchange [MeasurableSpace M] [BorelSpace M]
      [MeasurableSpace P.N] [BorelSpace P.N] [MeasurableSpace Q.N] [BorelSpace Q.N]
      [MeasurableSpace (WeylQuotient P.N Q.N 1)] [MeasurableSpace (WeylQuotient Q.N P.N 1)]
      {Z X Y : Type u} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
      {μM : Measure M} [SFinite μM] [μM.IsMulLeftInvariant] [μM.IsMulRightInvariant]
      {μP : Measure P.N} [SFinite μP] [μP.IsMulLeftInvariant]
      {μQ : Measure Q.N} [SFinite μQ] [μQ.IsMulLeftInvariant] [μQ.IsMulRightInvariant]
      {ν₀ : Measure Z} {ν : Measure X} {ν' : Measure Y} [SFinite ν₀] [SFinite ν] [SFinite ν']
      {ξ : Measure (WeylQuotient P.N Q.N 1)} {ξ' : Measure (WeylQuotient Q.N P.N 1)}
      (r : LeviParabolic.RadicalExchange K P Q μM μP μQ ν₀ ν ν' ξ ξ')
      (hj : P.Realizes Q τ ξ J) (hj' : Q.Realizes P τ' ξ' J')

/-- Compatibility of a linear map with the compact pairing, at a single fiber. -/
def IsCompactEmbedding (K : Subgroup G) (μ : Measure G) (b : InvariantPositiveForm π)
    (P : LeviParabolic M) (τ : Representation ℂ M V) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : P.toParabolic.sections τ →ₗ[ℂ] H) : Prop :=
  ∀ f g, ⟪e f, e g⟫_ℂ =
    ∫ k in (K : Set G), b.inner (P.toParabolic.eval τ f k) (P.toParabolic.eval τ g k) ∂μ

variable [SecondCountableTopology G] [BorelSpace G] {μ : Measure G}
    [SFinite μ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {S : Set (LeviParabolic M)} {d : ι → ℂ}
    {B : LeviParabolic M → Type*} [∀ P, NormedAddCommGroup (B P)] [∀ P, InnerProductSpace ℂ (B P)]

local notation "σ" => (fun (z : ℂ) (i : ι) => d i * z)
local notation "τ" => (fun z : ℂ => unramifiedTwist π A q (σ z))

/-- Simultaneous integral realization at reflected parameters gives the
adjunction required for one edge of the gallery. -/
theorem PairedIntegrals.pairing (b : InvariantPositiveForm π) (hs : IsSmooth π)
    (hd : ∀ i, conj (d i) = d i) (height : ∀ R ∈ S, R.HeightData K A)
    (e : ∀ R ∈ S, R.toParabolic.sections (τ 0) →ₗ[ℂ] B R)
    (he : ∀ R hR, IsCompactEmbedding K μ b R (τ 0) (e R hR))
    (T : ∀ z, SameLeviFamily M (τ z)) (hP : P ∈ S) (hQ : Q ∈ S) (z : ℂ)
    (h : PairedIntegrals K P Q (τ z) (τ (-conj z)) (T z P Q) (T (-conj z) Q P)) :
    GalleryProducts.Pairing (fun R hR => (height R hR).picture π q σ) e T P hP Q hQ z := by
  intro f g
  cases h with
  | of_exchange r hj hj' =>
    let X := (height P hP).picture π q σ
    let Y := (height Q hQ).picture π q σ
    have hinner := r.pairing (μ := μ) (height P hP).isOpen (height P hP).compact
      X.iwasawa Y.iwasawa b hs ((height P hP).open_character (q := q) (σ z))
      ((height Q hQ).open_character (q := q) (σ (-conj z))) (reflected_character d hd z)
      hj hj' (X.fiber z f) (Y.fiber (-conj z) g)
    rw [he Q hQ, he P hP]
    refine Eq.trans ?_ (hinner.trans ?_)
    · apply setIntegral_congr_fun (height Q hQ).isOpen.measurableSet
      intro k hk
      exact congrArg₂ b.inner (X.eval_operator Y (fun t => T t P Q) z f hk)
        (Y.eval_fiber (-conj z) g hk).symm
    · apply setIntegral_congr_fun (height P hP).isOpen.measurableSet
      intro k hk
      exact congrArg₂ b.inner (X.eval_fiber z f hk)
        (Y.eval_operator X (fun t => T t Q P) (-conj z) g hk).symm

end Langlands.Endoscopy.GenericIntertwining
