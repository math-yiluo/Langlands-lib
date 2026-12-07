import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleHaar
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonSphericalSection
import Langlands.Group.GL.PositiveIntertwiningSpherical

/-! # Spherical integrals on the strict inversion chamber -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean BlockShape MeasureTheory
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- The point at which the inducing function is evaluated in the inversion integral. -/
def inversionIntegralArgument (σ : Equiv.Perm (Fin B.length))
    (x : InversionCoordinates B σ → F) (g : Langlands.GeneralLinear N F) :
    Langlands.GeneralLinear N F :=
  (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g

private theorem continuous_inversionRadical (σ : Equiv.Perm (Fin B.length)) :
    Continuous (inversionRadical F B σ) := by
  let C := permutedShape B σ
  let extend (x : InversionCoordinates B σ → F) : C.RadicalCoordinates F :=
    fun ij a b => if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0
  have he : Continuous extend := by
    apply continuous_pi
    intro ij
    apply continuous_matrix
    intro a b
    change Continuous (fun x : InversionCoordinates B σ → F =>
      if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0)
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  exact continuous_subtype_val.comp (continuous_subtype_val.comp
    ((C.continuous_radicalCoordinates_symm F).comp he))

theorem continuous_inversionIntegralArgument (σ : Equiv.Perm (Fin B.length))
    (g : Langlands.GeneralLinear N F) : Continuous (fun x => inversionIntegralArgument σ x g) :=
  (continuous_const.mul (continuous_inversionRadical σ)).mul continuous_const

private theorem inversionRadical_one_eq (x : InversionCoordinates B 1 → F) :
    inversionRadical F B 1 x = 1 := by
  let C := permutedShape B 1
  have hz : (fun (ij : C.UpperPair) (a : Fin (C.size ij.1.1)) (b : Fin (C.size ij.1.2)) =>
      if h : (1 : Equiv.Perm (Fin B.length))⁻¹ ij.1.2 <
          (1 : Equiv.Perm (Fin B.length))⁻¹ ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0) = 0 := by
    funext ij
    ext a b
    exact dite_eq_right (not_lt_of_ge ij.2.le)
  change C.radicalMatrix F _ = 1
  rw [hz, ← C.radicalCoordinates_one F, ← radicalCoordinates_symm_apply_val,
    Equiv.symm_apply_apply]
  rfl

private theorem weylRepresentative_one_eq : weylRepresentative F B 1 = 1 := by
  have hm := weylRepresentative_mul_of_length_additive F B (σ := 1) (τ := 1)
    (by simp [permutationInversionCount_one])
  have h : weylRepresentative F B 1 = weylRepresentative F B 1 * weylRepresentative F B 1 := by
    rw [one_mul] at hm
    exact hm.trans (congrArg (fun w => w * weylRepresentative F B 1)
      (show weylRepresentative F (permutedShape B 1) 1 = weylRepresentative F B 1 from rfl))
  exact (mul_left_cancel (show weylRepresentative F B 1 * 1 =
    weylRepresentative F B 1 * weylRepresentative F B 1 by simpa only [mul_one] using h)).symm

section Integral

variable [MeasurableSpace F] [BorelSpace F]

/-- In a length-additive decomposition the product of the inversion integrals
can be computed in the two signed coordinate spaces, with the original Haar
measures. -/
theorem exists_measurePreserving_inversionArgument
    (μ : AdditiveHaarMeasure F) {σ τ : Equiv.Perm (Fin B.length)}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) :
    ∃ c : (InversionCoordinates B σ → F) ×
      (InversionCoordinates (permutedShape B σ) τ → F) → (InversionCoordinates B (τ * σ) → F),
      MeasurePreserving c
        ((Measure.pi fun _ : InversionCoordinates B σ => μ.measure).prod
          (Measure.pi fun _ : InversionCoordinates (permutedShape B σ) τ => μ.measure))
        (Measure.pi fun _ => μ.measure) ∧
      ∀ xy (g : Langlands.GeneralLinear N F),
        inversionIntegralArgument (τ * σ) (c xy) g =
          inversionIntegralArgument σ xy.1
            (inversionIntegralArgument (B := permutedShape B σ) τ xy.2 g) := by
  obtain ⟨c, hc, hrad⟩ := exists_inversionProduct B hlen μ.measure
  refine ⟨c, hc, fun xy g => ?_⟩
  rw [inversionIntegralArgument, inversionIntegralArgument, inversionIntegralArgument,
    weylRepresentative_mul_of_length_additive F B hlen, hrad xy, mul_inv_rev]
  group

variable {n : ℕ}

omit [BorelSpace F] in
private theorem isSingletonSphericalIntegral_one (μ : AdditiveHaarMeasure F) (t : Fin n → ℝ) :
    IsSingletonSphericalIntegral μ 1 t := by
  let : IsEmpty (InversionCoordinates (singletons n) (1 : Equiv.Perm (Fin n))) :=
    ⟨fun x => lt_asymm x.1.1.2 x.1.2⟩
  refine ⟨1, zero_lt_one, fun g => ?_⟩
  simp only [weylRepresentative_one_eq, inversionRadical_one_eq, inv_one, one_mul,
    Equiv.Perm.one_apply]
  rw [Measure.pi_of_empty (x := fun _ => 0)]
  exact ⟨integrable_const _, by simp [integral_const, Measure.real]⟩

set_option maxHeartbeats 450000 in
private theorem IsSingletonSphericalIntegral.mul
    {μ : AdditiveHaarMeasure F} {σ τ : Equiv.Perm (Fin n)} {t : Fin n → ℝ}
    (hσ : IsSingletonSphericalIntegral μ σ t)
    (hτ : IsSingletonSphericalIntegral μ τ (fun k => t (σ⁻¹ k)))
    (hlen : permutationInversionCount n (τ * σ) =
      permutationInversionCount n τ + permutationInversionCount n σ) :
    IsSingletonSphericalIntegral μ (τ * σ) t := by
  let B := singletons n
  let X := InversionCoordinates B σ → F
  let Y := InversionCoordinates B τ → F
  let Z := InversionCoordinates B (τ * σ) → F
  let μX : Measure X := Measure.pi fun _ => μ.measure
  let μY : Measure Y := Measure.pi fun _ => μ.measure
  let μZ : Measure Z := Measure.pi fun _ => μ.measure
  obtain ⟨c, hc, harg⟩ := exists_measurePreserving_inversionArgument (B := B) μ hlen
  change MeasurePreserving c (μX.prod μY) μZ at hc
  obtain ⟨C, hC, hσ⟩ := hσ
  obtain ⟨D, hD, hτ⟩ := hτ
  refine ⟨C * D, mul_pos hC hD, fun g => ?_⟩
  let gY (y : Y) := inversionIntegralArgument (B := B) τ y g
  let total (z : Z) := singletonSpherical t (inversionIntegralArgument (B := B) (τ * σ) z g)
  let fib (xy : X × Y) :=
    singletonSpherical t (inversionIntegralArgument (B := B) σ xy.1 (gY xy.2))
  let S (y : Y) := singletonSpherical (fun k => t (σ⁻¹ k)) (gY y)
  have htotal : Continuous total :=
    (continuous_singletonSpherical _).comp (continuous_inversionIntegralArgument _ _)
  have hgY : Continuous gY := continuous_inversionIntegralArgument _ _
  have hfib : Continuous fib :=
    (continuous_singletonSpherical _).comp
      ((continuous_const.mul ((continuous_inversionRadical _).comp continuous_fst)).mul
        (hgY.comp continuous_snd))
  have hcomp : total ∘ c = fib := funext fun xy => congrArg (singletonSpherical t) (harg xy g)
  have hslices (y : Y) : Integrable (fun x => fib (x, y)) μX ∧
      (∫ x, fib (x, y) ∂μX) = C * S y := hσ (gY y)
  have hIfib : Integrable fib (μX.prod μY) := by
    refine (integrable_prod_iff' hfib.aestronglyMeasurable).mpr ⟨
      Filter.Eventually.of_forall (fun y => (hslices y).1), ?_⟩
    refine ((hτ g).1.const_mul C).congr (Filter.Eventually.of_forall fun y => ?_)
    exact (hslices y).2.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (singletonSpherical_pos t _).le).symm))
  have hItotal : Integrable total μZ := by
    rw [← hc.map_eq]
    exact (integrable_map_measure htotal.aestronglyMeasurable hc.measurable.aemeasurable).mpr
      (hcomp.symm ▸ hIfib)
  change Integrable total μZ ∧
    ∫ z, total z ∂μZ = (C * D) * singletonSpherical (fun k => t ((τ * σ)⁻¹ k)) g
  refine ⟨hItotal, ?_⟩
  have hmap : (∫ z, total z ∂μZ) = ∫ xy, (total ∘ c) xy ∂(μX.prod μY) := by
    rw [← hc.map_eq] at hItotal ⊢
    exact integral_map hc.measurable.aemeasurable hItotal.aestronglyMeasurable
  rw [hmap, hcomp, integral_prod_symm fib hIfib]
  simp_rw [(hslices _).2]
  have hS : ∫ y, S y ∂μY = D * singletonSpherical (fun k => t (σ⁻¹ (τ⁻¹ k))) g := (hτ g).2
  rw [integral_const_mul, hS, ← mul_assoc]
  rfl

private theorem isSingletonSphericalIntegral_of_adjacent (μ : AdditiveHaarMeasure F)
    (hadj : ∀ i j : Fin n, j.val = i.val + 1 → ∀ t : Fin n → ℝ, 0 < t i - t j →
      IsSingletonSphericalIntegral μ (adjacentPerm i j) t)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ)
    (ht : ∀ ij ∈ permutationInversions n σ, 0 < t ij.1 - t ij.2) :
    IsSingletonSphericalIntegral μ σ t := by
  suffices h : ∀ k (σ : Equiv.Perm (Fin n)), permutationInversionCount n σ = k →
      ∀ t : Fin n → ℝ, (∀ ij ∈ permutationInversions n σ, 0 < t ij.1 - t ij.2) →
        IsSingletonSphericalIntegral μ σ t from h _ σ rfl t ht
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    clear σ t ht
    intro σ hk t ht
    by_cases hσ : σ = 1
    · subst σ
      exact isSingletonSphericalIntegral_one μ t
    have hd : ∃ i j : Fin n, i.val + 1 = j.val ∧ σ j < σ i := by
      cases n with
      | zero => exact (hσ (Subsingleton.elim _ _)).elim
      | succ _ => exact PositiveSpherical.exists_descent hσ
    obtain ⟨i, j, hij, hd⟩ := hd
    let τ := Equiv.swap i j
    have hprod : (σ * τ) * τ = σ := by simp [τ, mul_assoc]
    have hcount : permutationInversionCount n (σ * τ) + 1 = permutationInversionCount n σ :=
      permutationInversionCount_mul_simpleReflection hij hd
    have hlen : permutationInversionCount n ((σ * τ) * τ) =
        permutationInversionCount n (σ * τ) + permutationInversionCount n τ := by
      rw [hprod, show permutationInversionCount n τ = 1 from
        permutationInversionCount_simpleReflection hij]
      exact hcount.symm
    have hlt : i < j := by omega
    have hpair : (i, j) ∈ permutationInversions n σ :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hlt, hd⟩
    have ht' (ab) (hab : ab ∈ permutationInversions n (σ * τ)) :
        0 < t (τ⁻¹ ab.1) - t (τ⁻¹ ab.2) := by
      refine ht (τ⁻¹ ab.1, τ⁻¹ ab.2) ?_
      rw [← hprod, (permutationInversions_mul_of_length_additive (σ * τ) τ hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ab, hab, rfl⟩)
    exact hprod ▸ (hadj i j hij.symm t (ht _ hpair)).mul
      (ih _ (by omega) _ rfl _ ht') hlen

/-- The real positive spherical integral converges for strict real differences on all inversions. -/
theorem isSingletonSphericalIntegral_real (μ : AdditiveHaarMeasure ℝ)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ)
    (ht : ∀ ij ∈ permutationInversions n σ, 0 < t ij.1 - t ij.2) :
    IsSingletonSphericalIntegral μ σ t :=
  isSingletonSphericalIntegral_of_adjacent μ
    (fun _ _ hij u => isSingletonSphericalIntegral_adjacent_real hij μ u) σ t ht

/-- The complex positive spherical integral converges for strict real differences on all inversions. -/
theorem isSingletonSphericalIntegral_complex (μ : AdditiveHaarMeasure ℂ)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ)
    (ht : ∀ ij ∈ permutationInversions n σ, 0 < t ij.1 - t ij.2) :
    IsSingletonSphericalIntegral μ σ t :=
  isSingletonSphericalIntegral_of_adjacent μ
    (fun _ _ hij u => isSingletonSphericalIntegral_adjacent_complex hij μ u) σ t ht

end Integral

end Langlands.NormalizedIntertwining.Archimedean
