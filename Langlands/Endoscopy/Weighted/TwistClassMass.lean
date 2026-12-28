import Langlands.Endoscopy.Weighted.FrobeniusTwistAverage

/-! # The mass of one class of twists and its fixed-point count -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TwistAverage
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard Langlands.Ngo.Counting
open Langlands.GroupTheory Langlands.GroupoidCardinality
open scoped CategoryTheory.MonObj Classical
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

variable {S : Type*} [AddCommGroup S]

/-- Keep just the objects over one value of a class label. -/
def indicator {C : Type*} [Category C] (p : Weight C S) (l : S) : Weight C ℂ where
  val c := if p.val c = l then 1 else 0
  invariant f := by rw [p.invariant f]

private theorem invert [Fintype S] {C : Type*} [Category C] (h : IsFinite C)
    (p : Weight C S) (f : S → ℂ) (n : ℂ)
    (w : AddChar S ℂ → Weight C ℂ) (hw : ∀ ψ c, (w ψ).val c = ψ (-p.val c))
    (hc : ∀ ψ, coefficient f ψ = n * weightedCard h (w ψ)) (l : S) :
    f l = (Nat.card S : ℂ) * n * weightedCard h (indicator p l) := by
  let := h.classes
  let := Fintype.ofFinite (Skeleton C)
  rw [← evaluate f l]
  simp_rw [hc]
  unfold weightedCard
  simp only [Finset.mul_sum, hw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have he (x : C) (d : ℂ) :
      ∑ ψ : AddChar S ℂ, ψ l * (n * (ψ (-p.val x) / d)) =
        (Nat.card S : ℂ) * n * ((indicator p l).val x / d) := by
    calc
      _ = (∑ ψ : AddChar S ℂ, ψ (l - p.val x)) * n / d := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
        ring
      _ = _ := by
        rw [AddChar.sum_apply_eq_ite, sub_eq_zero, ← Nat.card_eq_fintype_card]
        by_cases h : p.val x = l
        · simp [indicator, h, div_eq_mul_inv, mul_assoc]
        · simp [indicator, h, Ne.symm h]
  exact he _ _

variable (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
  [LocallyOfFiniteType G.X.hom] (idx : Classes k G ≃* Multiplicative S)
  {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)
local notation "σ₀" => geometricFrobeniusOnPoints k G.toGrp
local notation "cl" => Langlands.GroupTheory.twistClass (σ₀)

omit [LocallyOfFiniteType G.X.hom] in
private theorem class_fixed (x : geometricPoints k G) : (cl) ((σ₀) x) = (cl) x := by
  symm
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff (N := (twistChange (σ₀)).range) _).mpr ⟨x,rfl⟩

/-- The Frobenius coinvariant of the twisting element is invariant along arrows. -/
def indexWeight : Weight (SchemeTwists k G a) S := by
  let := geometricAction k G a
  refine ⟨fun x => (idx ((cl) x.back.twist)).toAdd, ?_⟩
  intro x y f
  let p : geometricPoints k G := f.hom
  have hf : p • x.back = y.back := f.map_val
  have ht : p * x.back.twist * ((σ₀) p)⁻¹ = y.back.twist :=
    congrArg TwistedPoint.twist hf
  rw [← ht, map_mul (cl), map_mul (cl), map_inv (cl), class_fixed, mul_comm _ ((cl) x.back.twist),
    mul_assoc, mul_inv_cancel, mul_one]

variable [Fintype S] [QuasiCompact G.X.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]

/-- The contribution of all twisted objects in one class, with their full
changes of trivialization and automorphism denominators. -/
def classMass (l : S) : ℂ := weightedCard (schemeAverage.{u,0} k G X a).2.choose_spec.choose
  (indicator (indexWeight k G idx a) l)

/-- For a representative of any given twist the point count is the corresponding
class mass multiplied by the neutral order and the number of classes. -/
theorem fixed_card (z : geometricPoints k G) :
    letI := geometricAction k G a
    (Nat.card (FixedTwist z (pointFrobenius k X)) : ℂ) =
      (Nat.card S : ℂ) * neutralOrder k G k * classMass k G idx a (idx ((cl) z)).toAdd := by
  let := geometricAction k G a
  have hsur : Function.Surjective (fun p => (idx ((cl) p)).toAdd) :=
    Multiplicative.toAdd.surjective.comp (idx.surjective.comp
      (QuotientGroup.mk'_surjective (twistChange (σ₀)).range))
  obtain ⟨r, hr⟩ := hsur.hasRightInverse
  let f (l : S) : ℂ := Nat.card (FixedTwist (r l) (pointFrobenius k X))
  obtain ⟨-, F, hf, h⟩ := schemeAverage.{u,0} k G X a
  let := F
  obtain ⟨s,hs⟩ := (pointComponents k G).1.hasRightInverse
  let π := idx.toMonoidHom.comp (classMap k G)
  have hπ : Function.Surjective π := idx.surjective.comp (classMap_surjective k G)
  have hcounts : FixedCounts f k G a π s :=
    counts_of_representatives k G f idx r hr a (fun _ => rfl) s hs
  have hz : (cl) z = (cl) (r (idx ((cl) z)).toAdd) :=
    idx.injective (Multiplicative.toAdd.injective (hr _).symm)
  rw [card_congr (σ₀) _ (geometricAction_frobenius k G a) hz]
  let κ (ψ : AddChar S ℂ) := ψ.toMonoidHom.toHomUnits.comp π⁻¹
  have hκ (ψ) (p : geometricPoints k G) :
      κ ψ (componentProjection k G ((σ₀) p)) = κ ψ (componentProjection k G p) := by
    change ψ.toMonoidHom.toHomUnits (idx ((cl) ((σ₀) p)))⁻¹ =
      ψ.toMonoidHom.toHomUnits (idx ((cl) p))⁻¹
    rw [class_fixed]
  let w (ψ) := twistWeight (σ₀) (pointFrobenius k X) (geometricAction_frobenius k G a)
    ((κ ψ).comp (componentProjection k G)) (hκ ψ)
  refine invert hf (indexWeight k G idx a) f (neutralOrder k G k) w (fun _ _ => rfl) ?_ _
  intro ψ
  have he := h s hs ℂ (κ ψ) (hκ ψ)
  refine Eq.trans ?_ he.symm
  unfold FixedCounts at hcounts
  simp_rw [hcounts]
  have hq := quotient (fun l => ψ (-l) * f l) π hπ
  rw [trivial] at hq
  exact hq.symm

section Labels

private theorem discrete_bijective (I : Type*) :
    Function.Bijective fun i : I => toSkeleton (Discrete.mk i) := by
  constructor
  · intro i j h
    exact Discrete.eq_of_hom (Skeleton.isoOfEq h).hom
  · intro c
    exact ⟨((fromSkeleton (Discrete I)).obj c).as, toSkeleton_fromSkeleton_obj c⟩

theorem finiteDiscrete (I : Type*) [Finite I] : IsFinite (Discrete I) where
  groupoid := inferInstance
  classes := Finite.of_surjective _ (discrete_bijective I).surjective
  automorphisms i := by infer_instance

theorem card_discrete {I : Type*} [Fintype I] (w : Weight (Discrete I) ℂ) :
    weightedCard (finiteDiscrete I) w = ∑ i : I, w.val (Discrete.mk i) := by
  rw [weightedCard_eq_sum _ w Discrete.mk (discrete_bijective I)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Nonempty (Discrete.mk i ⟶ Discrete.mk i) := ⟨𝟙 _⟩
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, Nat.cast_one, div_one]

theorem stableCard_discrete (I : Type*) [Finite I] :
    stableCard (finiteDiscrete I) = (Nat.card I : ℂ) := by
  let := Fintype.ofFinite I
  rw [stableCard, card_discrete]
  simp [Nat.card_eq_fintype_card]

theorem stableCard_product {C : Type*} {D : Type*} [Category C] [Category D]
    (hC : IsFinite C) (hD : IsFinite D) :
    stableCard (hC.prod hD) = stableCard hC * stableCard hD := by
  simpa only [stableCard, Weight.prod, one_mul] using weightedCard_prod hC hD
    (⟨fun _ => (1 : ℂ), fun _ => rfl⟩) (⟨fun _ => (1 : ℂ), fun _ => rfl⟩)

private theorem weight_ext {C : Type*} [Category C] {w v : Weight C ℂ}
    (h : w.val = v.val) : w = v := by
  cases w
  cases v
  cases h
  rfl

/-- A single decomposition of the entire twisted groupoid suffices to evaluate
all the individual class masses. -/
theorem classMass_of_labels (U : S → Type v) [∀ l, Finite (U l)]
    {D : Type w} [Category D] (hD : IsFinite D)
    (e : SchemeTwists k G a ≌ Discrete (Σ l, U l) × D)
    (he : ∀ c, (indexWeight k G idx a).val c = (e.functor.obj c).1.as.1) (l : S) :
    classMass k G idx a l = (Nat.card (U l) : ℂ) * stableCard hD := by
  let w : Weight (Discrete (Σ l, U l)) S := ⟨fun i => i.as.1,
    fun {_ _} f => congrArg Sigma.fst (Discrete.eq_of_hom f)⟩
  let u : Weight D ℂ := ⟨fun _ => 1, fun _ => rfl⟩
  have hw : indicator (indexWeight k G idx a) l =
      ((indicator w l).prod u).pullback e.functor := by
    apply weight_ext
    funext c
    simp only [indicator, Weight.pullback, Weight.prod, u, w, he, mul_one]
  let : ∀ l, Fintype (U l) := fun _ => Fintype.ofFinite _
  have hw' : weightedCard (finiteDiscrete _) (indicator w l) = (Nat.card (U l) : ℂ) := by
    rw [card_discrete, Fintype.sum_sigma, Finset.sum_eq_single l]
    · simp [indicator, w, Nat.card_eq_fintype_card]
    · intro j _ hj
      simp [indicator, w, hj]
    · simp
  unfold classMass
  rw [hw]
  exact (weightedCard_pullback e ((finiteDiscrete _).prod hD) _).trans
    ((weightedCard_prod (finiteDiscrete _) hD _ u).trans
      (congrArg (· * stableCard hD) hw'))

end Labels
end Langlands.Endoscopy.Weighted.TwistAverage
