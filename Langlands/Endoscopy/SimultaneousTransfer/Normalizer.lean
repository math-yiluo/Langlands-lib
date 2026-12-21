import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter
import Langlands.Endoscopy.SimultaneousTransfer.RationalClassOpen
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.SourceLevi

open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)

/-- A normalizer element in the rational charts. Its inverse conjugation
acts on points and permutes the common regular rows. -/
structure Normalizer (g : rationalPoints X.G) where
  group : rationalPoints M.G ≃ₜ* rationalPoints M.G
  point : rationalPoints M.G ≃ₜ rationalPoints M.G
  row : ↥L.L.regular ≃ ↥L.L.regular
  incl : ∀ x, L.L.chart.i (group x) = g⁻¹ * L.L.chart.i x * g
  twisted : ∀ y, L.L.chart.j (point y) = (rationalTwist X.α).conj g (L.L.chart.j y)
  same : ∀ q, (row q).val.val = point q.val.val
  haar : MeasurePreserving group M.D.dg M.D.dg
  disc : ∀ q, sqrtDiscriminant M.α (row q).val.val = sqrtDiscriminant M.α q.val.val

namespace Normalizer
variable {L} {g : rationalPoints X.G} (A : L.Normalizer g)

theorem character (x : rationalPoints M.G) : M.D.ω (A.group x) = M.D.ω x := by
  rw [L.measures.character, MonoidHom.comp_apply, MonoidHom.comp_apply]
  change X.D.ω (L.L.chart.i (A.group x)) = X.D.ω (L.L.chart.i x)
  rw [A.incl,
    map_mul, map_mul, map_inv, mul_comm (X.D.ω g)⁻¹, mul_assoc, inv_mul_cancel, mul_one]

theorem orbit (x y : rationalPoints M.G) :
    A.point ((rationalTwist M.α).conj x y) =
      (rationalTwist M.α).conj (A.group x) (A.point y) := by
  apply L.L.j_injective
  rw [A.twisted, L.L.j_conj, L.L.j_conj, A.twisted, A.incl,
    ← TwistedSpace.conj_mul, ← TwistedSpace.conj_mul, ← mul_assoc g, mul_inv_cancel_left]

theorem ambient (q : L.L.regular) :
    (rationalTwist X.α).conj g (L.L.ambient q).val = (L.L.ambient (A.row q)).val := by
  change _ = L.L.chart.j (A.row q).val.val
  rw [A.same, A.twisted]
  rfl

/-- Neutral measures are transported by taking the two Levi comparisons
on either side of the ambient conjugation. -/
theorem neutral (coh : X.D.Coherent) (q : L.L.regular) :
    ∃ e : neutralPoints (M.D.model q.val).i ≃ₜ* neutralPoints (M.D.model (A.row q).val).i,
      (∀ x, (e x).val = A.group x.val) ∧
      MeasurePreserving e (M.D.neutral q.val).dh (M.D.neutral (A.row q).val).dh := by
  obtain ⟨a, ha, ma⟩ := L.measures.common q
  obtain ⟨b, hb, mb⟩ := L.measures.common (A.row q)
  obtain ⟨c, hc, mc⟩ := coh _ _ g (A.ambient q)
  refine ⟨(a.trans c).trans b.symm, ?_, ?_⟩
  · intro x
    apply L.L.chart.inj
    change L.L.chart.i (b.symm (c (a x))).val = _
    rw [← hb, b.apply_symm_apply, hc, ha, A.incl]
  · exact (MeasurePreserving.symm b.toHomeomorph.toMeasurableEquiv mb).comp (mc.comp ma)

/-- The weighted pullback of a test by inverse conjugation. -/
def tests : SchwartzBruhat (rationalPoints M.G) ≃ₗ[ℂ] SchwartzBruhat (rationalPoints M.G) where
  toFun f := (X.D.ω g : ℂ) • SchwartzBruhat.compLeftInverse f A.point A.point.symm
    A.point.continuous A.point.symm.continuous A.point.symm_apply_apply
  invFun f := ((X.D.ω g)⁻¹ : ℂˣ).val • SchwartzBruhat.compLeftInverse f A.point.symm A.point
    A.point.symm.continuous A.point.continuous A.point.apply_symm_apply
  left_inv f := by
    ext y
    change ((X.D.ω g)⁻¹ : ℂˣ).val * ((X.D.ω g : ℂ) * f (A.point (A.point.symm y))) = _
    rw [A.point.apply_symm_apply, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv f := by
    ext y
    change (X.D.ω g : ℂ) * (((X.D.ω g)⁻¹ : ℂˣ).val * f (A.point.symm (A.point y))) = _
    rw [A.point.symm_apply_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  map_add' f h := by
    ext y
    exact mul_add _ (f (A.point y)) (h (A.point y))
  map_smul' c f := by
    ext y
    exact mul_left_comm _ c (f (A.point y))

theorem orbital_tests (coh : X.D.Coherent) (q : L.L.regular)
    (f : SchwartzBruhat (rationalPoints M.G)) :
    M.tests.orbital q.val (A.tests f) =
      (X.D.ω g : ℂ) * M.tests.orbital (A.row q).val f := by
  let H := neutralPoints (M.D.model q.val).i
  let J := neutralPoints (M.D.model (A.row q).val).i
  obtain ⟨e, he, me⟩ := A.neutral coh q
  have mem (x : rationalPoints M.G) : A.group x ∈ J ↔ x ∈ H := by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨_, hx⟩
      have eq : y.val = x := A.group.injective ((he y).symm.trans (congrArg Subtype.val hy))
      exact eq ▸ y.property
    · intro hx
      rw [← show (e ⟨x, hx⟩).val = A.group x from he _]
      exact (e _).property
  let Q : LeftQuotient H ≃ₜ LeftQuotient J :=
    Homeomorph.Quotient.congr A.group.toHomeomorph (by
      intro x y
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ H ↔ A.group y * (A.group x)⁻¹ ∈ J
      rw [← map_inv, ← map_mul, mem])
  let m := M.D.neutral q.val
  let n := M.D.neutral (A.row q).val
  have mp : MeasurePreserving Q m.ν n.ν := by
    have comp := isCompatible_map_equiv A.group H J e he Q (fun _ => rfl) M.D.dg m.dh m.ν m.compat
    rw [A.haar.map_eq] at comp
    have same (dh : Measure J) [dh.IsMulRightInvariant] (eq : dh = n.dh)
        (hc : IsCompatible J M.D.dg dh (Measure.map Q m.ν)) : Measure.map Q m.ν = n.ν := by
      subst dh
      exact IsCompatible.unique n.closed hc n.compat
    let := isMulRightInvariant_map e (M.D.neutral q.val).dh
    exact ⟨Q.continuous.measurable, same _ me.map_eq comp⟩
  have ker : J ≤ M.D.ω.ker ↔ H ≤ M.D.ω.ker := by
    constructor
    · intro hj x hx
      exact (A.character x).symm.trans (hj ((mem x).mpr hx))
    · intro hh x hx
      obtain ⟨y, rfl⟩ := A.group.surjective x
      exact (A.character y).trans (hh ((mem y).mp hx))
  let v := weightedOrbit (rationalTwist M.α) (A.row q).val.val (M.D.le (A.row q).val) M.D.ω f
  let u := weightedOrbit (rationalTwist M.α) q.val.val (M.D.le q.val) M.D.ω (A.tests f)
  have pointwise (z : LeftQuotient H) : u z = (X.D.ω g : ℂ) * v (Q z) := by
    by_cases hh : H ≤ M.D.ω.ker
    · induction z using Quotient.inductionOn with
      | h x =>
        dsimp only [u, v]
        rw [weightedOrbit, weightedOrbit, dite_eq_left hh, dite_eq_left (ker.mpr hh)]
        change (M.D.ω x : ℂ) * ((X.D.ω g : ℂ) *
            f (A.point ((rationalTwist M.α).conj x q.val.val))) =
          _ * ((M.D.ω (A.group x) : ℂ) * f ((rationalTwist M.α).conj (A.group x) (A.row q).val.val))
        rw [A.character, A.orbit, A.same, mul_left_comm]
    · dsimp only [u, v]
      rw [weightedOrbit, weightedOrbit, dite_eq_right hh, dite_eq_right (mt ker.mp hh)]
      exact (mul_zero _).symm
  have integral : (∫ z, u z ∂m.ν) = (X.D.ω g : ℂ) * ∫ z, v z ∂n.ν := by
    simp_rw [pointwise]
    rw [integral_const_mul]
    exact congrArg _ (MeasurePreserving.integral_comp' (f := Q.toMeasurableEquiv) mp v)
  change sqrtDiscriminant M.α q.val.val * (∫ z, u z ∂m.ν) =
    _ * (sqrtDiscriminant M.α (A.row q).val.val * (∫ z, v z ∂n.ν))
  rw [integral, A.disc, mul_left_comm]

variable [CharZero F] (coh : X.D.Coherent)

include coh in
theorem kernel :
    M.tests.kernel.map A.tests.toLinearMap = M.tests.kernel := by
  have vanishes (f : M.tests.Test) : f ∈ M.tests.kernel ↔
      ∀ q : L.L.regular, M.tests.orbital q.val f = 0 := by
    constructor
    · intro hf q
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hf q.val)
    · intro h
      rw [← Tests.ker_classOf, LinearMap.mem_ker]
      apply SourceRestriction.eq_of_eval (L := L.L) M.d leviSeparation
      intro q
      rw [map_zero]
      exact h q
  have ker (f : M.tests.Test) : A.tests f ∈ M.tests.kernel ↔ f ∈ M.tests.kernel := by
    refine (vanishes (A.tests f)).trans (Iff.trans ?_ (vanishes f).symm)
    constructor
    · intro h q
      obtain ⟨r, rfl⟩ := A.row.surjective q
      exact (mul_eq_zero.mp ((A.orbital_tests coh r f).symm.trans (h r))).resolve_left
        (Units.ne_zero _)
    · intro h q
      exact (A.orbital_tests coh q f).trans (by rw [h, mul_zero])
  ext f
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (ker t).mpr ht
  · intro hf
    refine ⟨A.tests.symm f, (ker _).mp ?_, A.tests.apply_symm_apply f⟩
    rwa [LinearEquiv.apply_symm_apply]

/-- The action of this normalizer element on the orbital quotient. -/
def act : M.tests.Q ≃ₗ[ℂ] M.tests.Q :=
  Submodule.Quotient.equiv _ _ A.tests (A.kernel coh)

theorem eval (q : L.L.regular) (x : M.tests.Q) :
    M.tests.eval q.val (A.act coh x) = (X.D.ω g : ℂ) * M.tests.eval (A.row q).val x := by
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  exact A.orbital_tests coh q f

private theorem disc_conj : DiscriminantConjugacyStatement.{u} := by
  intro K _ _ _ _ _ G _ _ α a y
  exact sqrtDiscriminant_conj α a y

theorem constant (d : DescentLaws.{u}) (x : X.tests.Q) :
    A.act coh (L.constant d x) = L.constant d x := by
  apply SourceRestriction.eq_of_eval (L := L.L) M.d d.separation
  intro q
  rw [A.eval, L.eval, L.eval, Source.eval_conj coh X.d disc_conj orbitalCharacter _ _ g (A.ambient q),
    ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

theorem trivial (hm : M.D.Coherent) (m : rationalPoints M.G) (hg : g = L.L.chart.i m) :
    A.act coh = 1 := by
  apply LinearEquiv.ext
  intro x
  apply SourceRestriction.eq_of_eval (L := L.L) M.d leviSeparation
  intro q
  have he : (rationalTwist M.α).conj m q.val.val = (A.row q).val.val := by
    apply L.L.j_injective
    rw [L.L.j_conj, ← hg]
    exact A.ambient q
  have hw : M.D.ω m = X.D.ω g := by rw [hg, L.measures.character]; rfl
  rw [A.eval, Source.eval_conj hm M.d disc_conj orbitalCharacter _ _ m he, hw,
    ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rfl

variable {N : Subgroup (rationalPoints X.G)} (B : ∀ n : N, L.Normalizer n.val)

/-- The normalizer action on the quotient. Compatibility of the chosen
charts with multiplication follows from injectivity of the Levi embedding. -/
def representation : N →* (M.tests.Q ≃ₗ[ℂ] M.tests.Q) where
  toFun n := (B n).act coh
  map_one' := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
    change SchwartzBruhat (rationalPoints M.G) at f
    change M.tests.classOf ((B 1).tests f) = M.tests.classOf f
    apply congrArg M.tests.classOf
    change (B 1).tests f = f
    ext y
    have he : (B 1).point y = y := by
      apply L.L.j_injective
      rw [(B 1).twisted, OneMemClass.coe_one, twistedSpace_conj_one]
    change (X.D.ω 1 : ℂ) * f ((B 1).point y) = _
    rw [map_one, Units.val_one, one_mul, he]
  map_mul' n m := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
    change SchwartzBruhat (rationalPoints M.G) at f
    change M.tests.classOf ((B (n*m)).tests f) = M.tests.classOf ((B n).tests ((B m).tests f))
    apply congrArg M.tests.classOf
    change (B (n*m)).tests f = (B n).tests ((B m).tests f)
    ext y
    have he : (B (n*m)).point y = (B m).point ((B n).point y) := by
      apply L.L.j_injective
      rw [(B (n*m)).twisted, (B m).twisted, (B n).twisted, ← TwistedSpace.conj_mul]
      rfl
    change (X.D.ω (n.val * m.val) : ℂ) *
        f ((B (n*m)).point y) =
      (X.D.ω n.val : ℂ) * ((X.D.ω m.val : ℂ) *
        f ((B m).point ((B n).point y)))
    rw [map_mul, Units.val_mul, mul_assoc, he]

end Normalizer
end Langlands.Endoscopy.SimultaneousTransfer.SourceLevi
