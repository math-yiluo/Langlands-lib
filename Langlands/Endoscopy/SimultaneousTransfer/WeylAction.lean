import Langlands.Endoscopy.SimultaneousTransfer.NormalizerRegular
import Langlands.Endoscopy.SimultaneousTransfer.Normalizer
import Langlands.GroupScheme.Rational.LeviSplitComponentCentralizerProof
import Langlands.GroupScheme.Rational.RelativeWeylCharacterAction
import Langlands.Representation.Exponents.LeviNormalizerBridge
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCentralKernelStep
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.SimultaneousTransfer.SourceLevi

open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)

/-- The twisted normalizer modulo the Levi embeds, on choosing representatives,
in the finite character image of the normalizer of the split component. -/
instance finiteWeyl : Finite L.Weyl := by
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F M.G M.D.reductive).1
  let i := a ≫ L.L.levi ≫ L.L.incl
  have hi : IsClosedSubgroup i := ha.1.1.2.comp L.L.leviClosed
  have : IsClosedImmersion i.hom.hom.left := hi
  let : Finite (weylAction i).range := splitTorusWeylImageFinite F X.G A ha.1.1.1 i hi
  have hn (n : L.rationalNormalizer) : n.val ∈ normalizerPoints i := by
    obtain ⟨φ, hφ⟩ := L.algebraic n
    exact ⟨ha.automorphismRestrictionIso φ, ha.isNormalizingPoint_of_normalizes hφ⟩
  let r (w : L.Weyl) : normalizerPoints i := ⟨w.out.val, hn w.out⟩
  apply Finite.of_injective (fun w => (weylAction i).rangeRestrict (r w))
  intro w v h
  have he : weylAction i (r w) = weylAction i (r v) := congrArg Subtype.val h
  have hk : (r w)⁻¹ * r v ∈ (weylAction i).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  rw [ha.1.1.1.weylAction_ker i] at hk
  have hz := centralizerPoints_le_torusCentralizer i
    (show ((r w)⁻¹ * r v).val ∈ centralizerPoints i from hk)
  have hc : torusCentralizer i = SubgroupFunctor.range (L.L.levi ≫ L.L.incl) :=
    leviSplitComponentCentralizer F X.G X.D.reductive _ _ _ _ L.L.parabolic L.L.rational A a ha
  rw [hc] at hz
  obtain ⟨x, hx⟩ := SubgroupFunctor.mem_range.mp hz
  have eq : (QuotientGroup.mk w.out : L.Weyl) = QuotientGroup.mk v.out := by
    apply QuotientGroup.eq.mpr
    refine ⟨x, ?_⟩
    change L.L.chart.i x = w.out.val⁻¹ * v.out.val
    rw [L.L.points]
    exact hx
  exact (Quotient.out_eq w).symm.trans (eq.trans (Quotient.out_eq v))

private def modulus : L.rationalNormalizer →* ℝ≥0 where
  toFun n := mulEquivHaarChar (L.groupMap n)
  map_one' := by
    have e : L.groupMap 1 = ContinuousMulEquiv.refl _ := by
      ext x : 1
      apply L.L.chart.inj
      rw [L.groupMap_spec, OneMemClass.coe_one, inv_one, one_mul, mul_one]
      rfl
    rw [e, mulEquivHaarChar_refl]
  map_mul' n m := by
    have e : L.groupMap (n * m) = (L.groupMap n).trans (L.groupMap m) := by
      ext x : 1
      apply L.L.chart.inj
      change L.L.chart.i (L.groupMap (n * m) x) = L.L.chart.i (L.groupMap m (L.groupMap n x))
      rw [L.groupMap_spec, L.groupMap_spec, L.groupMap_spec, Subgroup.coe_mul]
      group
    rw [e, mulEquivHaarChar_trans]

private theorem modulus_inside : L.inside ≤ L.modulus.ker := by
  intro n hn
  obtain ⟨m, hm⟩ := hn
  change L.L.chart.i m = n.val at hm
  let : M.D.dg.IsMulRightInvariant :=
    HarishChandraSchwartz.rationalHaar_isMulRightInvariant M.D.reductive M.D.dg
  have e : ⇑(L.groupMap n) = (· * m) ∘ (m⁻¹ * ·) := by
    funext x
    apply L.L.chart.inj
    rw [L.groupMap_spec, Function.comp_apply, map_mul, map_mul, map_inv, hm]
  have h : MeasurePreserving (L.groupMap n) M.D.dg M.D.dg := by
    rw [e]
    exact (measurePreserving_mul_right M.D.dg m).comp (measurePreserving_mul_left M.D.dg m⁻¹)
  change mulEquivHaarChar (L.groupMap n) = 1
  have same (ν : Measure (rationalPoints M.G)) [ν.IsHaarMeasure] (he : ν = M.D.dg) :
      Measure.haarScalarFactor M.D.dg ν = 1 := by
    subst ν
    exact Measure.haarScalarFactor_self _
  rw [mulEquivHaarChar_eq M.D.dg]
  exact same _ h.map_eq

/-- The modulus factors through the finite Weyl group, so is trivial. -/
theorem groupMap_haar (n : L.rationalNormalizer) :
    MeasurePreserving (L.groupMap n) M.D.dg M.D.dg := by
  let c : L.Weyl →* ℝ≥0 := QuotientGroup.lift L.inside L.modulus L.modulus_inside
  let w : L.Weyl := QuotientGroup.mk n
  have hw : c w ^ orderOf w = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have h : mulEquivHaarChar (L.groupMap n) = 1 :=
    (pow_eq_one_iff_of_nonneg (show 0 ≤ c w from zero_le) (orderOf_pos w).ne').mp hw
  have he := mulEquivHaarChar_smul_map M.D.dg (L.groupMap n)
  rw [h, one_smul] at he
  exact ⟨(L.groupMap n).continuous.measurable, he⟩

private def shift (n : L.rationalNormalizer) (q : L.L.regular) : L.L.regular :=
  Classical.choose (L.regular n q)

private theorem shift_spec (n : L.rationalNormalizer) (q : L.L.regular) :
    (L.shift n q).val.val = L.twistedMap n q.val.val :=
  (Classical.choose_spec (L.regular n q)).1

private theorem undo (n : L.rationalNormalizer) (q : L.L.regular) :
    L.shift n⁻¹ (L.shift n q) = q := by
  apply Subtype.ext
  apply Subtype.ext
  apply L.L.j_injective
  rw [L.shift_spec, L.twistedMap_spec, L.shift_spec, L.twistedMap_spec,
    ← TwistedSpace.conj_mul, Subgroup.coe_inv, mul_inv_cancel, ParabolicChart.conj_one]

def normalizerChart (n : L.rationalNormalizer) : L.Normalizer n.val where
  group := L.groupMap n
  point := L.twistedMap n
  row := ⟨L.shift n, L.shift n⁻¹, L.undo n, by
    intro q
    simpa only [inv_inv] using L.undo n⁻¹ q⟩
  incl := L.groupMap_spec n
  twisted := L.twistedMap_spec n
  same := L.shift_spec n
  haar := L.groupMap_haar n
  disc q := (Classical.choose_spec (L.regular n q)).2

variable (coh : X.D.Coherent)

include coh in
/-- On the common regular rows, coherence for the ambient space suffices
for the conjugacy formula inside the Levi. -/
theorem Normalizer.inner_eval {g : rationalPoints X.G} (A : L.Normalizer g)
    (m : rationalPoints M.G) (hg : g = L.L.chart.i m) (q : L.L.regular) (x : M.tests.Q) :
    M.tests.eval (A.row q).val x = ((X.D.ω g)⁻¹ : ℂˣ).val * M.tests.eval q.val x := by
  obtain ⟨e, he, hp⟩ := A.neutral coh q
  have hconj (a) : (e a).val = m⁻¹ * a.val * m := by
    apply L.L.chart.inj
    rw [he, A.incl, hg, map_mul, map_mul, map_inv]
  have hq : (rationalTwist M.α).conj m q.val.val = (A.row q).val.val := by
    apply L.L.j_injective
    rw [L.L.j_conj, ← hg]
    exact A.ambient q
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  change SchwartzBruhat (rationalPoints M.G) at f
  have orb (z : rationalPoints M.G) (hz : (rationalTwist M.α).conj m q.val.val = z)
      (le : neutralPoints (M.D.model (A.row q).val).i ≤ (rationalTwist M.α).centralizer z) :
      orbital (rationalTwist M.α) z le (M.D.neutral (A.row q).val) M.D.ω f =
      ((M.D.ω m)⁻¹ : ℂˣ).val *
        orbital (rationalTwist M.α) q.val.val (M.D.le q.val) (M.D.neutral q.val) M.D.ω f := by
    subst z
    exact (orbitalCharacter _ _ m _ _ (M.D.le q.val) le M.D.dg _ _ e hconj hp M.D.ω f).1
  have hw : M.D.ω m = X.D.ω g := by rw [hg, L.measures.character]; rfl
  change sqrtDiscriminant M.α (A.row q).val.val *
    orbital (rationalTwist M.α) _ (M.D.le (A.row q).val) (M.D.neutral (A.row q).val) M.D.ω f =
    _ * (sqrtDiscriminant M.α q.val.val *
      orbital (rationalTwist M.α) _ (M.D.le q.val) (M.D.neutral q.val) M.D.ω f)
  rw [A.disc, orb _ hq, hw, mul_left_comm]

variable [CharZero F]

theorem kills : L.inside ≤ (Normalizer.representation coh L.normalizerChart).ker := by
  intro n hn
  obtain ⟨m, he⟩ := hn
  change (L.normalizerChart n).act coh = 1
  apply LinearEquiv.ext
  intro x
  apply SourceRestriction.eq_of_eval (L := L.L) M.d leviSeparation
  intro q
  rw [Normalizer.eval, Normalizer.inner_eval L coh (L.normalizerChart n) m he.symm q x,
    ← mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]
  rfl

/-- Weighted conjugation on Levi orbital classes, factored through the
quotient of the twisted rational normalizer by the Levi. -/
def weylAction : L.Weyl →* (M.tests.Q ≃ₗ[ℂ] M.tests.Q) :=
  QuotientGroup.lift L.inside (Normalizer.representation coh L.normalizerChart) (L.kills coh)

theorem weylAction_range :
    (L.weylAction coh).range = (Normalizer.representation coh L.normalizerChart).range := by
  ext a
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨QuotientGroup.mk n, rfl⟩

theorem weylAction_constant (d : DescentLaws.{u}) (w : L.Weyl) (x : X.tests.Q) :
    L.weylAction coh w (L.constant d x) = L.constant d x := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  exact (L.normalizerChart n).constant coh d x

end Langlands.Endoscopy.SimultaneousTransfer.SourceLevi
