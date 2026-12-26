import Langlands.Stabilization.Geometric.ProperExpansion
import Langlands.Stabilization.Geometric.LocalizationProof

/-! Regrouping the stable expansions by the semisimple parts of their images. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

private theorem sigma_finsum {I : Type*} [Finite I] {J : I → Type*}
    (t : (Σ i, J i) → ℂ) (ht : ∀ i, (Function.support fun j => t ⟨i, j⟩).Finite) :
    (∑ᶠ x, t x) = ∑ᶠ i, ∑ᶠ j, t ⟨i, j⟩ := by
  let _ := Fintype.ofFinite I
  let s := fun i => (ht i).toFinset
  have h : Function.support t ⊆ (Finset.univ.sigma s : Set (Σ i, J i)) :=
    fun x hx => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (ht x.1).mem_toFinset.mpr hx⟩
  rw [finsum_eq_sum_of_support_subset _ h, Finset.sum_sigma, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ =>
    (finsum_eq_sum_of_support_subset _ (ht i).coe_toFinset.ge).symm

namespace CoefficientFamilies

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (C : CoefficientFamilies.{u,v,w,r} D) (k : GeometricRange)

private theorem finite_parts (hd : C.LowerDiscrete k)
    (hb : ∀ e, (C.proper.aux e).BoundedPreimages) :
    T.LocallyFinite {p | C.lowerFibre k p ≠ 0} := by
  let _ := C.proper.reps.finite
  intro X hX
  let parts := fun e => {p : ζ.Part V | ¬ Disjoint X (ζ.locus V p) ∧
    ∃ d i, C.lower k ⟨e, d⟩ ≠ 0 ∧ (C.proper.aux e).image d = some ⟨p, i⟩}
  have he (e) : (parts e).Finite := by
    obtain ⟨Y, hY, hy⟩ := hb e X hX
    let φ := fun d => ((C.proper.aux e).image d).map Sigma.fst
    have h := (hd e Y hY).image φ
    apply Set.Finite.of_finite_image (f := (some : ζ.Part V → Option (ζ.Part V)))
      _ (Option.some_injective _).injOn
    refine h.subset ?_
    rintro _ ⟨p, ⟨hm, d, i, hc, hi⟩, rfl⟩
    exact ⟨d, ⟨hc, hy d _ hi hm⟩, by simp [φ, hi]⟩
  refine (Set.finite_iUnion he).subset ?_
  rintro p ⟨hp, hm⟩
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hp
  exact Set.mem_iUnion.mpr ⟨x.val.1.1, hm, x.val.1.2, x.val.2,
    Finsupp.mem_support_iff.mp hx, x.property⟩

private theorem fibre_ne {p : ζ.Part V} (h : C.properSum k p ≠ 0) :
    C.lowerFibre k p ≠ 0 := by
  intro hz
  apply h
  rw [properSum, CoefficientFibre.proper, hz, map_zero]

private theorem lower_finite (hd : C.LowerDiscrete k) (e) (g : (C.proper.aux e).tests.space) :
    (Function.support (C.lowerTerm k e g)).Finite := by
  let E := C.proper.aux e
  apply (hd e (E.tests.support g) ⟨{g}, by simp [E]⟩).subset
  intro d h
  obtain ⟨hc, he⟩ := mul_ne_zero_iff.mp (show C.lowerTerm k e g d ≠ 0 from h)
  exact ⟨hc, fun hdis => he ((localization E.basis).1 _ (E.basis.B d.val.1 d.val.2) g hdis)⟩

private theorem lower_stable (e) (g : (C.proper.aux e).tests.space)
    (hg : g ∈ (C.proper.aux e).basis.stablyNull) : C.lowerForm k e g = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  have h : (C.proper.aux e).basis.stablyNull ≤
      LinearMap.ker ((C.proper.aux e).basis.endoscopic d.val) := d.property
  exact mul_eq_zero_of_right _ (LinearMap.mem_ker.mp (h hg))

private theorem lower_linear (hd : C.LowerDiscrete k) (e) (a : ℂ)
    (g h : (C.proper.aux e).tests.space) :
    C.lowerForm k e (a • g + h) = a * C.lowerForm k e g + C.lowerForm k e h := by
  have ha : (Function.support fun d => a * C.lowerTerm k e g d).Finite :=
    (C.lower_finite k hd e g).subset fun _ hd => (mul_ne_zero_iff.mp hd).2
  unfold lowerForm
  rw [mul_finsum, ← finsum_add_distrib ha (C.lower_finite k hd e h)]
  apply finsum_congr
  intro d
  simp only [lowerTerm, map_add, map_smul, smul_eq_mul, mul_add, mul_left_comm a]

private def weighted (g : ∀ e, (C.proper.aux e).tests.space) (x : C.proper.Pair) : ℂ :=
  ((C.proper.aux x.1).weight : ℂ) * C.lowerTerm k x.1 (g x.1) x.2

private theorem weighted_sum (hd : C.LowerDiscrete k) (g : ∀ e, (C.proper.aux e).tests.space) :
    (∑ᶠ x, C.weighted k g x) = ∑ᶠ e, ((C.proper.aux e).weight : ℂ) * C.lowerForm k e (g e) := by
  let _ := C.proper.reps.finite
  rw [sigma_finsum]
  · apply finsum_congr
    intro e
    rw [lowerForm, mul_finsum]
    rfl
  · intro e
    exact (C.lower_finite k hd e (g e)).subset fun _ h => (mul_ne_zero_iff.mp h).2

private def forgetPart (y : Σ p, C.proper.Fibre p) : C.proper.Pair := y.2.val.1

private theorem forget_injective : Function.Injective C.forgetPart := by
  rintro ⟨p, ⟨⟨x, i⟩, hi⟩⟩ ⟨q, ⟨⟨y, j⟩, hj⟩⟩ h
  change x = y at h
  subst y
  have he : (⟨p, i⟩ : D.ΔE) = ⟨q, j⟩ := Option.some.inj (hi.symm.trans hj)
  cases he
  rfl

private theorem proper_eval (hm : C.proper.Matches)
    (f : T.space) (g : ∀ e, (C.proper.aux e).tests.space)
    (hg : ∀ e, (C.proper.aux e).Match f (g e)) (p : ζ.Part V) :
    (C.properSum k p).val f =
      ∑ x ∈ (C.lowerFibre k p).support, C.weighted k g (C.forgetPart ⟨p, x⟩) := by
  simp only [properSum, CoefficientFibre.proper, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he := (hm x.val.1.1).2 f _ (hg _) x.val.1.2
  rw [x.property] at he
  unfold weighted forgetPart lowerTerm
  dsimp only
  rw [he, mul_left_comm]
  rfl

private theorem regroup (hd : C.LowerDiscrete k)
    (hs : T.LocallyFinite {p | C.lowerFibre k p ≠ 0}) (hm : C.proper.Matches)
    (f : T.space) (g : ∀ e, (C.proper.aux e).tests.space)
    (hg : ∀ e, (C.proper.aux e).Match f (g e)) :
    D.blockSum (C.properSum k) f =
      ∑ᶠ e, ((C.proper.aux e).weight : ℂ) * C.lowerForm k e (g e) := by
  have h := hs (T.support f) ⟨{f}, by simp⟩
  let s := h.toFinset
  let t := fun p => (C.lowerFibre k p).support
  have hleft : (Function.support fun p => (C.properSum k p).val f) ⊆ (s : Set (ζ.Part V)) := by
    intro p hp
    change (C.properSum k p).val f ≠ 0 at hp
    refine h.mem_toFinset.mpr ⟨C.fibre_ne k (fun hz => hp (by rw [hz]; rfl)), ?_⟩
    exact fun hdis => hp ((localization D).1 p _ f hdis)
  have hright : Function.support (C.weighted k g) ⊆
      ((s.sigma t).image C.forgetPart : Set C.proper.Pair) := by
    rintro ⟨e, d⟩ hx
    change ((C.proper.aux e).weight : ℂ) * (C.lower k ⟨e, d⟩ *
      (C.proper.aux e).basis.endoscopic d.val (g e)) ≠ 0 at hx
    obtain ⟨hc, he⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).2
    rw [(hm e).2 f _ (hg e) d] at he
    cases hi : (C.proper.aux e).image d with
    | none => rw [hi] at he; exact (he rfl).elim
    | some δ =>
      obtain ⟨p, i⟩ := δ
      rw [hi] at he
      let x : C.proper.Fibre p := ⟨(⟨e, d⟩, i), hi⟩
      have ht : x ∈ t p := Finsupp.mem_support_iff.mpr hc
      have hp : p ∈ s := h.mem_toFinset.mpr
        ⟨Finsupp.support_nonempty_iff.mp ⟨x, ht⟩,
          fun hdis => he ((localization D).1 p (D.B p i) f hdis)⟩
      exact Finset.mem_image.mpr ⟨⟨p, x⟩, Finset.mem_sigma.mpr ⟨hp, ht⟩, rfl⟩
  unfold DistributionBasis.blockSum
  rw [← C.weighted_sum k hd g, finsum_eq_sum_of_support_subset _ hleft,
    finsum_eq_sum_of_support_subset _ hright, Finset.sum_image C.forget_injective.injOn,
    Finset.sum_sigma]
  exact Finset.sum_congr rfl fun p _ => C.proper_eval k hm f g hg p

end CoefficientFamilies

theorem properExpansion : ProperExpansionStatement.{u,v,w,r} := by
  intro F _ _ G Z ζ V T D C k hd hb
  have h := C.finite_parts k hd hb
  refine ⟨h, ?_, fun e => ⟨C.lower_finite k hd e, C.lower_stable k e,
    C.lower_linear k hd e⟩, C.regroup k hd h⟩
  intro X hX
  exact (h X hX).subset fun _ hp => ⟨C.fibre_ne k hp.1, hp.2⟩

end Langlands.Stabilization.Geometric
