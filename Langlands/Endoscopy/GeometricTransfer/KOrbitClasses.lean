import Langlands.Endoscopy.GeometricTransfer.KCocycle

/-! # Rational conjugacy in a real K-space and centralizer cohomology -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Langlands.Endoscopy.GeometricTransfer.KFrame
open MW SimultaneousTransfer

variable (K : KSpace)

/-- Rational conjugacy stays inside a single component. -/
def Rational (q r : K.points) : Prop :=
  ∃ b : (K.family.component q.1).points, r = ⟨q.1, twistedAction (K.θ q.1) b q.2⟩

theorem rational_iff (j : K.family.Index) (x y : (K.family.component j).points) :
    Rational K ⟨j, x⟩ ⟨j, y⟩ ↔ (rationalTwist (K.θ j)).IsConjugate ⊤ x y := by
  have hh (b : (K.family.component j).points) :
      (rationalTwist (K.θ j)).conj b x = twistedAction (K.θ j) b⁻¹ x := by
    rw [twistedAction, GrpObj.inv_comp, inv_inv]
    rfl
  constructor
  · rintro ⟨b, he⟩
    have h := eq_of_heq (Sigma.mk.inj he).2
    exact ⟨b⁻¹, Subgroup.mem_top _, (hh b⁻¹).trans (by rw [inv_inv]; exact h.symm)⟩
  · rintro ⟨b, _, rfl⟩
    exact ⟨b⁻¹, congrArg (Sigma.mk j) (hh b)⟩

namespace CentralCocycle
variable {K} {p q r : K.points} {z w : CentralCocycle K p}

/-- Cohomology by the full geometric centralizer of the base point. -/
def classes (K : KSpace) (p : K.points) : Setoid (CentralCocycle K p) where
  r z w := ∃ s : K.Geo p.1, twistedAction (K.θ p.1) s (basePoint K p) = basePoint K p ∧
    ∀ σ : Gamma, w.val σ = s⁻¹ * z.val σ * (galArrow σ ≫ s)
  iseqv := by
    constructor
    · exact fun z => ⟨1, act_one _ _, fun σ => by rw [MonObj.comp_one, inv_one, one_mul, mul_one]⟩
    · rintro z w ⟨s, hs, ho⟩
      refine ⟨s⁻¹, ?_, fun σ => ?_⟩
      · exact (congrArg (twistedAction (K.θ p.1) s⁻¹) hs.symm).trans
          (by rw [← act_mul, inv_mul_cancel, act_one])
      · rw [ho, GrpObj.comp_inv]
        group
    · rintro z w v ⟨s, hs, ho⟩ ⟨t, ht, he⟩
      refine ⟨s * t, by rw [act_mul, ht, hs], fun σ => ?_⟩
      rw [he, ho, MonObj.comp_mul]
      group

abbrev Class (K : KSpace) (p : K.points) := Quotient (classes K p)

def toClass (z : CentralCocycle K p) : Class K p := Quotient.mk _ z

theorem Represents.change (hz : z.Represents q) (h : z.toClass = w.toClass) : w.Represents q := by
  obtain ⟨g, hg, he⟩ := hz
  obtain ⟨s, hs, ho⟩ := Quotient.exact h
  refine ⟨g * s, by rw [act_mul, hs, hg], fun σ => ?_⟩
  rw [ho, he, MonObj.comp_mul]
  group

theorem Represents.unique (hz : z.Represents q) (hw : w.Represents q) : z.toClass = w.toClass := by
  obtain ⟨g, hg, he⟩ := hz
  obtain ⟨b, hb, hd⟩ := hw
  apply Quotient.sound
  refine ⟨g⁻¹ * b, ?_, fun σ => ?_⟩
  · rw [act_mul, ← hb, hg, ← act_mul, inv_mul_cancel, act_one]
  · rw [hd, he, MonObj.comp_mul, GrpObj.comp_inv]
    group

theorem Represents.move (hz : z.Represents q) (h : Rational K q r) : z.Represents r := by
  obtain ⟨b, rfl⟩ := h
  obtain ⟨g, hg, he⟩ := hz
  refine ⟨changePoint K p.1 q.1 b * g, ?_, fun σ => ?_⟩
  · exact (rational_act K p.1 q.1 b q.2).trans (by rw [hg, act_mul])
  · have h := changePoint_gal K p.1 q.1 b σ
    rw [he, MonObj.comp_mul, mul_inv_rev]
    conv_rhs => lhs; lhs; rhs; arg 1; rw [h]
    group

theorem Represents.rational (hz : z.Represents q) (hw : z.Represents r) : Rational K q r := by
  rcases q with ⟨j, x⟩
  rcases r with ⟨k, y⟩
  obtain ⟨g, hg, he⟩ := hz
  obtain ⟨b, hb, hd⟩ := hw
  dsimp only at hg he hb hd
  have hu (σ : Gamma) : u K p.1 k σ = (b * g⁻¹) * u K p.1 j σ * (galArrow σ ≫ (b * g⁻¹))⁻¹ := by
    calc
      _ = b * z.val σ * (galArrow σ ≫ b)⁻¹ := by rw [hd]; group
      _ = _ := by rw [he, MonObj.comp_mul, GrpObj.comp_inv]; group
  have hj := unique_component K p.1 j k (b * g⁻¹) hu
  subst k
  have hf (σ : Gamma) : b * g⁻¹ = u K p.1 j σ * (galArrow σ ≫ (b * g⁻¹)) * (u K p.1 j σ)⁻¹ := by
    conv_rhs => lhs; lhs; rw [hu σ]
    group
  obtain ⟨a, ha, _⟩ := descend_group K p.1 j _ hf
  refine ⟨a, congrArg (Sigma.mk j) (chartPoint_injective K p.1 j ?_)⟩
  rw [rational_act, ha, hg, hb, ← act_mul, inv_mul_cancel_right]

theorem Represents.eq_iff (hz : z.Represents q) (hw : w.Represents r) :
    z.toClass = w.toClass ↔ Rational K q r :=
  ⟨fun h => (hz.change h).rational hw, fun h => (hz.move h).unique hw⟩

end CentralCocycle

open CentralCocycle
variable {K} {p : K.points}

abbrev GeometricOrbit (K : KSpace) (p : K.points) := {q : K.points // K.Conjugate p q}

/-- Cohomological label of a point in the geometric orbit. -/
def label (q : GeometricOrbit K p) : Class K p :=
  (Classical.choose ((exists_iff K p q.val).mpr q.property)).toClass

theorem label_eq (q : GeometricOrbit K p) {z : CentralCocycle K p} (h : z.Represents q.val) :
    label q = z.toClass :=
  (Classical.choose_spec ((exists_iff K p q.val).mpr q.property)).unique h

theorem label_eq_iff (q r : GeometricOrbit K p) : label q = label r ↔ Rational K q.val r.val :=
  (Classical.choose_spec ((exists_iff K p q.val).mpr q.property)).eq_iff
    (Classical.choose_spec ((exists_iff K p r.val).mpr r.property))

theorem label_surjective : Function.Surjective (label (K := K) (p := p)) := by
  intro c
  induction c using Quotient.inductionOn with
  | _ z =>
    obtain ⟨q, hq⟩ := z.exists_point
    exact ⟨⟨q, (exists_iff K p q).mp ⟨z, hq⟩⟩, label_eq _ hq⟩

/-- Rational conjugacy as an equivalence relation on the geometric orbit. -/
def rationalClasses (K : KSpace) (p : K.points) : Setoid (GeometricOrbit K p) where
  r q r := Rational K q.val r.val
  iseqv := by
    constructor
    · exact fun q => (label_eq_iff q q).mp rfl
    · exact fun {q r} h => (label_eq_iff r q).mp ((label_eq_iff q r).mpr h).symm
    · exact fun {q r s} h e => (label_eq_iff q s).mp
        (((label_eq_iff q r).mpr h).trans ((label_eq_iff r s).mpr e))

/-- Rational conjugacy classes over all components in the geometric orbit
correspond to centralizer classes in the simply connected image. -/
def orbitEquiv (K : KSpace) (p : K.points) : Quotient (rationalClasses K p) ≃ Class K p :=
  Equiv.ofBijective (Quotient.lift label (fun q r => (label_eq_iff q r).mpr)) (by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | _ q =>
        induction b using Quotient.inductionOn with
        | _ r => exact fun h => Quotient.sound ((label_eq_iff q r).mp h)
    · intro z
      obtain ⟨q, hq⟩ := label_surjective z
      exact ⟨Quotient.mk _ q, hq⟩)

/-- The same classification for a transversal, with no finiteness assumption. -/
def transversalEquiv {I : Type*} (a : I → GeometricOrbit K p)
    (unique : ∀ i j, Rational K (a i).val (a j).val → i = j)
    (cover : ∀ q : GeometricOrbit K p, ∃ i, Rational K (a i).val q.val) : I ≃ Class K p :=
  Equiv.ofBijective (fun i => label (a i)) (by
    constructor
    · exact fun i j e => unique i j ((label_eq_iff (a i) (a j)).mp e)
    · intro z
      obtain ⟨q, rfl⟩ := label_surjective z
      obtain ⟨i, hi⟩ := cover q
      exact ⟨i, (label_eq_iff (a i) q).mpr hi⟩)

end Langlands.Endoscopy.GeometricTransfer.KFrame
