import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions
import Langlands.Endoscopy.GenericIntertwining.FrameWeightTransportProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPathProof

/-! # Transport of nilradical weights and comparison of the two normalizations -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Aubert.General
open CoTempered.WeylInversions (move)
open scoped Classical Pointwise

universe u v l g t w

namespace ArthurNormalization

variable {k : Kind} {n : ℕ} {K : Type l} [Field K] {G : Type g} [Group G]
  {L M : Levi k n} {a : Signed n} {U : Frame k n K G} {x : G}

private theorem center (ha : L.Relative M a) (y : Lattice n) :
    a.act y ∈ M.splitCenter ↔ y ∈ L.splitCenter :=
  center_iff ha (Function.LeftInverse.injective (Signed.inverse_act_act a)) a.dotProduct_act y

theorem mem_nilradicalWeights_conjugate (hu : U.Faithful) (hx : U.read x = matrix k K a)
    (ha : L.Relative M a) (H : Subgroup G) (β : Weight n) :
    move a β ∈ nilradicalWeights U M (conjugateSubgroup x H) ↔ β ∈ nilradicalWeights U L H := by
  change weightTransport a β ∈ _ ↔ _
  simp only [nilradicalWeights, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨s,⟨hs,h⟩,he⟩
    obtain ⟨r,rfl⟩ := Function.RightInverse.surjective (Signed.act_inverse_act a) s
    refine ⟨r,⟨?_,(positiveOn_conjugate hu hx ha.1 (center ha) H r).mp h⟩,(weightTransport a).injective ?_⟩
    · have hr := Coroot.act_mem_union (Signed.valid_inverse ha.1) hs
      rwa [Signed.inverse_act_act] at hr
    · rw [weightTransport_restrict a (center ha), he]
  · rintro ⟨r,⟨hr,h⟩,rfl⟩
    exact ⟨a.act r,⟨Coroot.act_mem_union ha.1 hr,(positiveOn_conjugate hu hx ha.1 (center ha) H r).mpr h⟩,
      (weightTransport_restrict a (center ha) r).symm⟩

private theorem move_not_positive (hm : M.Standard) (ha : L.Relative M a)
    {β : Weight n} (hβ : β ∈ positiveWeights L) :
    move a β ∉ positiveWeights M ↔ -move a β ∈ positiveWeights M := by
  constructor
  · intro hn
    obtain ⟨hneq,h⟩ := Finset.mem_erase.mp hβ
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    have e : move a (restrict L r) = restrict M (a.act r) := weightTransport_restrict a (center ha) r
    have hne : move a (restrict L r) ≠ 0 := (weightTransport a).injective.ne hneq
    rcases Finset.mem_union.mp (Coroot.act_mem_union ha.1 (Finset.mem_union_left _ hr)) with hp|hp
    · exact (hn (Finset.mem_erase.mpr ⟨hne,Finset.mem_image.mpr ⟨_,hp,e.symm⟩⟩)).elim
    · exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hne, Finset.mem_image.mpr
        ⟨_,Finset.mem_neg'.mp hp,by rw [map_neg,e]⟩⟩
  · intro h hin
    exact Finset.disjoint_left.mp (ClassicalWeight.disjoint hm) hin (Finset.mem_neg'.mpr h)

variable [TopologicalSpace G] [NonarchimedeanGroup G] {D D' : Parabolic G}

theorem nilradicalWeights_sdiff (hu : U.Faithful) (hm : M.Standard) (ha : L.Relative M a)
    (x : Lift D D') (hx : U.read x.rep = matrix k K a)
    (hL : nilradicalWeights U L D.P = positiveWeights L)
    (hM : nilradicalWeights U M D'.P = positiveWeights M) :
    nilradicalWeights U L D.P \ nilradicalWeights U L x.pullback.P =
      RelativeInversions.inverted (positiveWeights L) (positiveWeights M) (move a) := by
  have he : conjugateSubgroup x.rep x.pullback.P = D'.P := by
    ext b
    change b ∈ conjugateSubgroup x.rep (conjugateSubgroup x.rep⁻¹ D'.P) ↔ _
    simp [mul_assoc]
  ext β
  rw [Finset.mem_sdiff, hL, RelativeInversions.inverted, Finset.mem_filter,
    ← mem_nilradicalWeights_conjugate hu hx ha, he, hM]
  exact and_congr_right fun h => move_not_positive hm ha h

theorem arrow_parabolics {κ : Type w} (std : κ → Parabolic G) (i j : κ)
    (x : Lift (std i) (std j)) : (std i).toLevi ∈ parabolicsWithLevi std (std i).M ∧
      x.pullback ∈ parabolicsWithLevi std (std i).M := by
  constructor
  · refine ⟨i,1,?_,?_,?_⟩ <;> ext b <;> simp
  · exact ⟨j,x.rep⁻¹,conjugateSubgroup_eq _ x.levi_iff,rfl,rfl⟩

end ArthurNormalization

open ArthurNormalization PadicClassical
open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne

namespace PadicClassical

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {ψ : AdditiveCharacter F E} (C : Constants.{u,v} F E ψ)
  {k : Kind} {n : ℕ} (L M : Levi k n) (S : Splitting F E ψ)
  (pair : Weight n → Pair.{u,v} F E) (hc : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
  (a : Signed n) {ι : Type t} [Fintype ι] (wt : ι → Lattice n) (lam : ι → ℂ)

theorem arrowAt_zero : arrowAt C L M S pair hc a wt 0 = arrow C L M S pair hc a := by
  simp only [arrowAt, arrow, blockExponent, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]

private theorem cancel_lambda (z e : ℂˣ) (b : ℂ) :
    (↑(z⁻¹ * e) : ℂ) * ((z : ℂ) * b) = (e : ℂ) * b := by
  rw [Units.val_mul, mul_mul_mul_comm, Units.inv_mul, one_mul]

theorem rankOne_product :
    (∏ β ∈ RelativeInversions.inverted (positiveWeights L) (positiveWeights M) (move a),
      rankOneFactor C.conventions (pair β) (hc β) (blockExponent wt β lam)) =
        (arrowAt C L M S pair hc a wt lam : ℂ) * weylFactor C L M S pair hc a wt lam := by
  unfold arrowAt RelativeInversions.multiplier weylFactor
  rw [cancel_lambda, Units.coe_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [rankOneFactor, Constants.conventions, div_eq_mul_inv]
  ac_rfl

end PadicClassical

theorem padicArthurInversions : PadicArthurInversionsStatement.{u,v,l,g,t,w} := by
  intro k n K _ G _ _ _ κ std U L M i j x a hu hm ha hx hL hM hp
  have hdiff := nilradicalWeights_sdiff hu hm ha x hx hL hM
  refine ⟨hdiff, ?_⟩
  intro p _ F E ψ C S pair hc ι _ wt
  refine ⟨arrowAt_zero C L M S pair hc a wt, ?_⟩
  intro lam
  obtain ⟨hQ,hQ'⟩ := arrow_parabolics std i j x
  rw [normalizingFactor_frameWeightData hp C.conventions wt pair hc lam hQ hQ']
  change (∏ β ∈ nilradicalWeights U L (std i).P \ nilradicalWeights U L x.pullback.P, _) = _
  rw [hdiff]
  exact rankOne_product C L M S pair hc a wt lam

end Langlands.Endoscopy.GenericIntertwining
