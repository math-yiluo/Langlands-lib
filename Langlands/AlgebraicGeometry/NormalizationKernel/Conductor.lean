import Langlands.AlgebraicGeometry.NormalizationKernel.Slice
import Langlands.AlgebraicGeometry.Picard.InfinitesimalTensorNilpotence

/-! # The finite conductor square and its scalar extensions -/

noncomputable section

universe u

open Module Function
open scoped TensorProduct

namespace Langlands.AlgebraicGeometry.NormalizationKernel

/-- The data needed to compare units along a finite conductor square. The auxiliary ideal
allows coefficients chosen upstairs to be replaced by coefficients downstairs. -/
structure Reduces {C D A B : Type u} [CommRing C] [CommRing D] [CommRing A] [CommRing B]
    (f : C →+* D) (i : A →+* B) (β : D →+* B) : Prop where
  onto : Surjective β
  detect : ∀ d, (∃ a, i a = β d) ↔ ∃ c, f c = d
  auxiliary : ∃ J : Ideal B, (∀ b, ∃ a, b - i a ∈ J) ∧ ∀ a, i a ∈ J → IsNilpotent a

variable {k C D : Type u} [Field k] [CommRing C] [CommRing D] [Algebra k C] [Algebra k D]
  {Q : Type u} [AddCommGroup Q] [Module k Q] (f : C →ₐ[k] D) (g : D →ₗ[k] Q)

/-- The largest ideal of the upper algebra contained in the image of the lower one,
written using the additive quotient map. -/
def conductor : Ideal D where
  carrier := {d | ∀ x : D, g (d * x) = 0}
  zero_mem' x := by simp
  add_mem' := by intro d e hd he x; rw [add_mul, map_add, hd, he, add_zero]
  smul_mem' := by intro r d hd x; rw [smul_eq_mul, mul_comm r, mul_assoc]; exact hd _

abbrev residue := D ⧸ conductor g
abbrev reduce := Ideal.Quotient.mkₐ k (conductor g)
abbrev lower := (reduce g |>.comp f).range
abbrev inclusion := (lower f g).val

lemma conductor_zero (d : D) (hd : reduce g d = 0) : g d = 0 := by
  have h : d ∈ conductor g := Ideal.Quotient.eq_zero_iff_mem.mp hd
  simpa using h 1

/-- Although the original algebras need not be finite dimensional, their conductor
quotients are finite dimensional whenever the additive quotient is. -/
theorem finite_residue [FiniteDimensional k Q] (he : Exact f.toLinearMap g) (hg : Surjective g) :
    FiniteDimensional k (residue g) := by
  obtain ⟨σ, hσ⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg)
  let l : D →ₗ[k] Q × (Q →ₗ[k] Q) := g.prod
    { toFun := fun d => g.comp ((Algebra.lmul k D d).comp σ)
      map_add' := by intro d e; ext q; simp
      map_smul' := by intro r d; ext q; simp }
  have hl (d : D) : l d = 0 ↔ reduce g d = 0 := by
    constructor
    · intro h
      have hd : g d = 0 := congrArg Prod.fst h
      obtain ⟨c, hc⟩ := (he d).mp hd
      change f c = d at hc
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      intro x
      have hx : g (x - σ (g x)) = 0 := by
        rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
      obtain ⟨a, ha⟩ := (he _).mp hx
      change f a = _ at ha
      have h1 : g (d * (x - σ (g x))) = 0 := (he _).mpr ⟨c * a, by
        change f (c * a) = _
        rw [map_mul, hc, ha]⟩
      have h2 : g (d * σ (g x)) = 0 := LinearMap.congr_fun (congrArg Prod.snd h) (g x)
      rwa [mul_sub, map_sub, h2, sub_zero] at h1
    · intro h
      refine Prod.ext (conductor_zero g d h) (LinearMap.ext fun q => ?_)
      have hj : d ∈ conductor g := Ideal.Quotient.eq_zero_iff_mem.mp h
      exact hj _
  let q := (reduce g).toLinearMap
  have hq : Surjective q := Ideal.Quotient.mk_surjective
  have hk : LinearMap.ker q ≤ LinearMap.ker l := fun d h => (hl d).mpr h
  let m := q.liftOfSurjective hq ⟨l, hk⟩
  apply Module.Finite.of_injective m
  rw [injective_iff_map_eq_zero]
  intro b
  obtain ⟨d, rfl⟩ := hq b
  exact fun h => (hl d).mp ((LinearMap.equivOfSurjective_apply hq hk).symm.trans h)

/-- The quotient map on the two finite algebras. -/
def defectMap : residue g →ₗ[k] Q :=
  (reduce g).toLinearMap.liftOfSurjective Ideal.Quotient.mk_surjective
    ⟨g, fun d hd => conductor_zero g d hd⟩

@[simp] lemma defectMap_reduce (d : D) : defectMap g (reduce g d) = g d :=
  LinearMap.equivOfSurjective_apply _ _

lemma defectMap_exact (he : Exact f.toLinearMap g) :
    Exact (inclusion f g).toLinearMap (defectMap g) := by
  intro b
  obtain ⟨d, rfl⟩ := (Ideal.Quotient.mkₐ_surjective k (conductor g)) b
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (he d).mp ((defectMap_reduce g d).symm.trans h)
    exact ⟨⟨_, a, rfl⟩, congrArg (reduce g) ha⟩
  · rintro ⟨⟨_, c, rfl⟩, hc⟩
    rw [← hc]
    exact (defectMap_reduce g (f c)).trans ((he _).mpr ⟨c, rfl⟩)

lemma defectMap_surjective (hg : Surjective g) : Surjective (defectMap g) := by
  intro x
  obtain ⟨d, rfl⟩ := hg x
  exact ⟨_, defectMap_reduce g d⟩

theorem residue_dimension [FiniteDimensional k Q] (he : Exact f.toLinearMap g)
    (hg : Surjective g) :
    finrank k Q + finrank k (lower f g) = finrank k (residue g) := by
  have := finite_residue f g he hg
  have h := LinearMap.finrank_range_add_finrank_ker (defectMap g)
  rwa [LinearMap.range_eq_top.mpr (defectMap_surjective g hg), finrank_top,
    (defectMap_exact f g he).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (show Injective (inclusion f g).toLinearMap from
      Subtype.val_injective)] at h

section Change
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (R : Type u) [CommRing R] [Algebra k R]

private theorem auxiliary_extended [FiniteDimensional k B] [IsAlgClosed k] (i : A →ₐ[k] B)
    (hi : Injective i) :
    ∃ J : Ideal (R ⊗[k] B), (∀ b, ∃ a, b - extend R i a ∈ J) ∧
      ∀ a, extend R i a ∈ J → IsNilpotent a := by
  obtain ⟨J, hs, hn⟩ := exists_ideal i
  let q := Ideal.Quotient.mkₐ k J
  let p := q.comp i
  have hp : Surjective p := by
    intro b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k J b
    obtain ⟨a, ha⟩ := hs b
    exact ⟨a, (Ideal.Quotient.eq.mpr ha).symm⟩
  have : FiniteDimensional k A := Module.Finite.of_injective i.toLinearMap hi
  have : IsNoetherianRing A := isNoetherian_of_tower k inferInstance
  have hnil : IsNilpotent (RingHom.ker p.toRingHom) := by
    apply (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mpr
    intro a ha
    obtain ⟨n, hn⟩ := hn a (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    exact (mem_nilradical).mpr ⟨n, hi (by rw [map_pow, hn, map_zero])⟩
  have heq (a : R ⊗[k] A) : extend R q (extend R i a) = extend R p a := by
    induction a using TensorProduct.inductionOn with
    | tmul => simp [extend, p]
    | add u v hu hv => simp only [map_add, hu, hv]
  refine ⟨RingHom.ker (extend R q), fun b => ?_, fun a ha => ?_⟩
  · obtain ⟨a, ha⟩ := (show Surjective (extend R p) from Algebra.TensorProduct.map_surjective
      _ _ Function.surjective_id hp) (extend R q b)
    exact ⟨a, RingHom.mem_ker.mpr (by rw [map_sub, heq, ha, sub_self])⟩
  · have hk : IsNilpotent (RingHom.ker (extend R p)) :=
      Picard.InfinitesimalTensorNilpotence.tensor_ker_isNilpotent (S := R) p hp hnil
    have hmem : a ∈ RingHom.ker (extend R p) := RingHom.mem_ker.mpr
      ((heq a).symm.trans (RingHom.mem_ker.mp ha))
    obtain ⟨n, hn : _ = ⊥⟩ := hk
    exact ⟨n, by simpa only [hn, Ideal.mem_bot] using Ideal.pow_mem_pow hmem n⟩

/-- The conductor comparison, including descent detection, over an arbitrary parameter algebra. -/
theorem reduces_extended [IsAlgClosed k] [FiniteDimensional k Q] (he : Exact f.toLinearMap g)
    (hg : Surjective g) :
    Reduces (extend R f).toRingHom (extend R (inclusion f g)).toRingHom
      (extend R (reduce g)).toRingHom := by
  have := finite_residue f g he hg
  have hmap (d : R ⊗[k] D) :
      (defectMap g).baseChange R (extend R (reduce g) d) = g.baseChange R d := by
    induction d using TensorProduct.inductionOn with
    | tmul => simp only [extend, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        LinearMap.baseChange_tmul, defectMap_reduce]
    | add u v hu hv => simp only [map_add, hu, hv]
  have e : Exact (extend R f) (g.baseChange R) := lTensor_exact R he hg
  have e' : Exact (extend R (inclusion f g)) ((defectMap g).baseChange R) :=
    lTensor_exact R (defectMap_exact f g he) (defectMap_surjective g hg)
  refine ⟨Algebra.TensorProduct.map_surjective _ _ Function.surjective_id
    (Ideal.Quotient.mkₐ_surjective _ _), fun d => ?_,
    auxiliary_extended R (inclusion f g) Subtype.val_injective⟩
  refine (e' (extend R (reduce g) d)).symm.trans ?_
  rw [hmap]
  exact e d

end Change

end Langlands.AlgebraicGeometry.NormalizationKernel
