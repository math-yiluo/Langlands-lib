import Langlands.Endoscopy.Weighted.StableTwistAverage
import Langlands.Ngo.Counting.SchemeCocycle
import Langlands.GaloisCohomology.FiniteField.TwistEvaluationProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof

/-! # Stable averaging over Frobenius classes of a commutative group scheme -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TwistAverage
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard Langlands.Ngo.Counting
open Langlands.GroupTheory Langlands.ProfiniteCohomology
open scoped CategoryTheory.MonObj Classical
universe u v w x y t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

section
variable {P M : Type*} [CommGroup P] [MulAction P M] (σ : P ≃* P) (τ : M ≃ M)
  (he : ∀ p m, τ (p • m) = σ p • τ m)

/-- Translation by a change of trivialization identifies the two fixed-point sets. -/
def translate (p h : P) : FixedTwist p τ ≃ FixedTwist (h * (σ h)⁻¹ * p) τ :=
  Equiv.subtypeEquiv (MulAction.toPerm h) (by
    intro m
    change p • τ m = m ↔ (h * (σ h)⁻¹ * p) • τ (h • m) = h • m
    rw [he, ← mul_smul, mul_right_comm _ p, mul_assoc h, inv_mul_cancel, mul_one, mul_smul]
    exact (MulAction.injective h).eq_iff.symm)

include he in
theorem card_congr {p q : P} (h : Langlands.GroupTheory.twistClass σ p =
    Langlands.GroupTheory.twistClass σ q) : Nat.card (FixedTwist p τ) = Nat.card (FixedTwist q τ) := by
  have eq : Langlands.GroupTheory.twistClass σ (q * p⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨g, hg⟩ := (QuotientGroup.eq_one_iff (N := (twistChange σ).range) (q * p⁻¹)).mp eq
  change g * (σ g)⁻¹ = q * p⁻¹ at hg
  have hc := Nat.card_congr (translate σ τ he p g)
  rwa [hg, inv_mul_cancel_right] at hc
end

variable (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
  [LocallyOfFiniteType G.X.hom]
local notation "σ₀" => geometricFrobeniusOnPoints k G.toGrp
local notation "cl" => Langlands.GroupTheory.twistClass (σ₀)

/-- Twists modulo change of trivialization by geometric points. -/
abbrev Classes := TwistCoinvariants (σ₀)

/-- Lang surjectivity on the neutral component lets the twist class descend
to the geometric component group. -/
def classMap : componentGroup k G →* Classes k G :=
  QuotientGroup.lift (neutralInclusion k G).range (cl) (by
    intro p hp
    have h : componentProjection k G p = 1 := (QuotientGroup.eq_one_iff _).mpr hp
    obtain ⟨g, _, hg⟩ := (neutralPoint k G).2.2.2.1 p h
    exact (QuotientGroup.eq_one_iff (N := (twistChange (σ₀)).range) p).mpr ⟨g, hg⟩)

theorem classMap_surjective : Function.Surjective (classMap k G) := by
  intro z
  obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (twistChange (σ₀)).range z
  exact ⟨componentProjection k G p, rfl⟩

variable [QuasiCompact G.X.hom]

theorem finite_classes : Finite (Classes k G) := by
  have := (pointComponents k G).2.1 (inferInstance : QuasiCompact G.X.hom)
  exact Finite.of_surjective _ (classMap_surjective k G)

/-- For a finite type group the classes are the full continuous first cohomology. -/
theorem classes_equiv [IsSmoothRep (pointModule k G)] :
    ∃ e : pointH1 k G ≃* Classes k G, ∀ z : pointCocycles k G,
      e (pointClass k G z) = (cl) (cocycleValue k G z
        (FiniteField.geometricFrobenius k (AlgebraicClosure k))) := by
  obtain ⟨e, he, -⟩ := twistEvaluation.{u,u,u} k (geometricPoints k G)
  have := finite_classes k G
  let f : CommGroup.torsion (Classes k G) ≃* Classes k G :=
    MulEquiv.ofBijective (CommGroup.torsion (Classes k G)).subtype
      ⟨Subtype.val_injective, fun c => ⟨⟨c, isOfFinOrder_of_finite c⟩, rfl⟩⟩
  exact ⟨e.trans f, he⟩

variable {S : Type*} [AddCommGroup S] [Fintype S] (f : S → ℂ)
  (idx : Classes k G ≃* Multiplicative S) (r : S → geometricPoints k G)
  (hr : ∀ l, (idx (Langlands.GroupTheory.twistClass
    (geometricFrobeniusOnPoints k G.toGrp) (r l))).toAdd = l)
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (a : SchemeAction G.toGrp X)

omit [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [QuasiCompact G.X.hom]
  [Fintype S] in
include hr in
theorem counts_of_representatives (h : letI := geometricAction k G a
    ∀ l, (Nat.card (FixedTwist (r l) (pointFrobenius k X)) : ℂ) = f l)
    (s : componentGroup k G → geometricPoints k G) (hs : Function.RightInverse s (componentProjection k G)) :
    FixedCounts f k G a (idx.toMonoidHom.comp (classMap k G)) s := by
  let := geometricAction k G a
  intro b
  let l := (idx (classMap k G b)).toAdd
  have hc : (cl) (s b) = (cl) (r l) := by
    apply idx.injective
    apply Multiplicative.toAdd.injective
    rw [hr]
    exact congrArg (fun z => (idx (classMap k G z)).toAdd) (hs b)
  rw [card_congr (σ₀) _ (geometricAction_frobenius k G a) hc]
  exact h l

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (j : PadicAlgCl ℓ ≃+* ℂ)

include hr in
theorem stable_of_representatives (h : letI := geometricAction k G a
    ∀ l, (Nat.card (FixedTwist (r l) (pointFrobenius k X)) : ℂ) = f l) :
    coefficient f 1 = j (stableTrace ℓ k G a) := by
  obtain ⟨s, hs⟩ := (pointComponents k G).1.hasRightInverse
  exact stable f ℓ k G a j (idx.toMonoidHom.comp (classMap k G))
    (idx.surjective.comp (classMap_surjective k G)) s hs
    (counts_of_representatives k G f idx r hr a h s hs)

/-- The average can be taken directly over continuous cohomology by choosing
any cocycle in each class and evaluating it at geometric Frobenius. -/
theorem stable_over_classes [IsSmoothRep (pointModule k G)] [Fintype (pointH1 k G)]
    (z : pointH1 k G → pointCocycles k G) (hz : ∀ l, pointClass k G (z l) = l) :
    letI := geometricAction k G a
    j (stableTrace ℓ k G a) = (∑ l, (Nat.card (FixedTwist
      (cocycleValue k G (z l) (FiniteField.geometricFrobenius k (AlgebraicClosure k)))
      (pointFrobenius k X)) : ℂ)) / (Nat.card (pointH1 k G) : ℂ) := by
  let := geometricAction k G a
  obtain ⟨e, he⟩ := classes_equiv k G
  let r (l : Additive (pointH1 k G)) := cocycleValue k G (z l.toMul)
    (FiniteField.geometricFrobenius k (AlgebraicClosure k))
  let f (l : Additive (pointH1 k G)) := (Nat.card (FixedTwist (r l) (pointFrobenius k X)) : ℂ)
  let idx : Classes k G ≃* Multiplicative (Additive (pointH1 k G)) :=
    e.symm.trans { toFun := fun x => Multiplicative.ofAdd (Additive.ofMul x)
                   invFun := fun x => x.toAdd.toMul
                   left_inv := fun _ => rfl
                   right_inv := fun _ => rfl
                   map_mul' := fun _ _ => rfl }
  have hr (l) : (idx ((cl) (r l))).toAdd = l := by
    unfold r
    rw [← he, hz]
    exact congrArg Additive.ofMul (e.symm_apply_apply l.toMul)
  rw [← stable_of_representatives k G f idx r hr a ℓ j (fun _ => rfl), trivial,
    Nat.card_congr (Additive.toMul : Additive (pointH1 k G) ≃ pointH1 k G)]
  exact congrArg (· / (Nat.card (pointH1 k G) : ℂ))
    (Fintype.sum_equiv Additive.toMul _ _ (fun _ => rfl))

end Langlands.Endoscopy.Weighted.TwistAverage
