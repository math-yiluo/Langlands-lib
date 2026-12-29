import Langlands.Stabilization.Geometric.Descent.RepresentativeRatios
import Langlands.Stabilization.Geometric.Descent.ConjugateLines
import Langlands.Stabilization.Geometric.UnipotentOrbitProof

/-! # Conjugation on unipotent orbital lines with arbitrary normalizations -/

noncomputable section

open Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped Classical CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_locallyCompact
  GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {U : GeometricTests ζ S}
    {D : DistributionBasis ζ S U} {V : H.UnipotentRepresentatives S}

theorem RepresentativeRatios.lift (h : RepresentativeRatios D k V)
    (i : ↥(D.ΓunipAt k)) (hi : i.val ∈ Set.range D.orbital) :
    ∃ a : UnipotentLift D k, a.label = i := by
  obtain ⟨c, hc⟩ := hi
  have hmem : (⟨k, 1⟩ : H.Points S) ∈ (D.semisimple (D.orbital c)).val := by
    rw [hc, show (D.semisimple i.val).val = _ from i.property]
    exact Z.mem_orbit (Z.domain S) _ _
  obtain ⟨y, hy, hp⟩ := (D.orbitalPart c).mem_iff.mp hmem
  have hu (v : S) : ((H.localGroup v.val).component (k v)).Unipotent (y v) := by
    obtain ⟨t, ht, _, he⟩ := (hp v).2
    change y v = 1 * t at he
    rw [he, one_mul]
    exact ht
  choose b hb hby using fun v => V.covers v (k v) (y v) (hu v)
  have hbu (v : S) : ((H.localGroup v.val).component (k v)).Unipotent (b v) := by
    obtain ⟨g, hg⟩ := isConj_iff.mp (hby v).symm
    rw [← hg]
    exact (hu v).conj g
  let z : Z.domain S k := ⟨b, Z.unipotent_mem_domain U.arch k b hbu⟩
  obtain ⟨e, m, r, hm⟩ := h z hb hbu
  obtain ⟨g, hg⟩ := (Z.heightCorrection U.arch).conjugator k z.val y hby
  have he : e = c := by
    apply Subtype.ext
    rw [← Z.orbit_eq_of_point (c := c) hy]
    symm
    apply Z.orbit_eq_of_point (x := ⟨k, y⟩)
    rw [← hm.represents]
    refine ⟨1, g, congrArg (Sigma.mk k) ?_⟩
    rw [map_one, one_mul, hg]
  subst e
  exact ⟨⟨z, hbu, c, hc.symm ▸ i.property, m, r, hm⟩, Subtype.ext hc⟩

namespace UnipotentLift

theorem detects (a : UnipotentLift D k) : a.DetectsConjugacy := by
  intro y hy hm
  rw [← a.normalized.represents] at hm
  obtain ⟨z, g, he⟩ := hm
  have h := eq_of_heq (Sigma.mk.inj he).2
  subst y
  have hz := ((unipotentOrbit D).2 k a.point.val a.unipotent z g.val).mp hy
  subst z
  rw [map_one, one_mul]
  exact IsConj.symm (isConj_iff.mpr ⟨g.val, rfl⟩)

private theorem ratio_pos {y : Z.domain S k} {m n : OrbitalLift.QuotientMeasure y}
    {c : ζ.OrbitalClass S} {r s : ℂˣ}
    (hm : D.OrbitalRatio c m r) (hn : D.OrbitalRatio c n s) :
    0 < ((↑(r / s) : ℂ)).re := by
  obtain ⟨f, hf⟩ : ∃ f : U.space, D.invariant (D.orbital c) f ≠ 0 := by
    by_contra! hz
    exact D.invariant_ne_zero _ (LinearMap.ext hz)
  have he : OrbitalLift.value m f = (↑(orbitalScale m n) : ℂ) * OrbitalLift.value n f := by
    rw [LocalDescendant.orbitalLift_value_eq, LocalDescendant.orbitalLift_value_eq,
      orbitalScale_spec m n, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rw [hm.value_eq, hn.value_eq, ← mul_assoc] at he
  rw [Units.val_div_eq_div_val, (div_eq_iff s.ne_zero).mpr (mul_right_cancel₀ hf he),
    Complex.ofReal_re]
  exact_mod_cast (pos_of_ne_zero (orbitalScale_ne_zero m n))

/-- The quotient of the two ratios has positive real part, even when the
two unipotent lifts use different points in the same orbital class. -/
theorem relative_pos (a b : UnipotentLift D k) (he : b.label = a.label) :
    0 < ((↑(b.ratio / a.ratio) : ℂ)).re := by
  obtain ⟨v, hv⟩ := isConj_iff.mp (a.isConj_of_label_eq b b.detects he.symm)
  obtain ⟨g, hg⟩ := (Z.heightCorrection U.arch).conjugator k a.point.val b.point.val
    (fun w => isConj_iff.mpr ⟨v w, congrFun hv w⟩)
  have hy : b.point = twistedConj (MonoidHom.id _) g⁻¹ a.point := by
    apply Subtype.ext
    rw [twistedConj_apply, inv_inv]
    exact hg.symm
  have ho : b.orbit = a.orbit := D.orbital.injective (congrArg Subtype.val he)
  have hn : ∃ n : OrbitalLift.QuotientMeasure b.point, D.OrbitalRatio b.orbit n a.ratio := by
    rw [hy, ho]
    refine ⟨a.measure.move g⁻¹, ?_, fun f =>
      (a.measure.move_integrable g⁻¹ _).mpr (a.normalized.integrable f), fun f =>
        (a.measure.move_eval g⁻¹ _).trans (a.normalized.value_eq f)⟩
    rw [← hy, ← ho, b.normalized.represents]
  exact ratio_pos b.normalized hn.choose_spec

end UnipotentLift

/-- The test relation for a unipotent orbital coordinate, with positivity
on the stabilizer of its label. -/
theorem RepresentativeRatios.translate (h : RepresentativeRatios D k V)
    (d : LocalDescendant q x k) (g : localLifts q x)
    (i : ↥(D.ΓunipAt k)) (hi : i.val ∈ Set.range D.orbital) :
    ∃ (b : ↥(D.ΓunipAt k)) (z : ℂˣ), b.val ∈ Set.range D.orbital ∧
      (b = i → 0 < (z : ℂ).re) ∧ ∀ f t, ConjugateTest (d.testValues U) g f t →
        D.invariant i.val t = (z : ℂ) * D.invariant b.val f := by
  obtain ⟨a, rfl⟩ := h.lift i hi
  obtain ⟨b, _, ⟨P⟩⟩ := h.transportable d a g
  refine ⟨b.label, b.ratio / a.ratio, ⟨b.orbit, rfl⟩, a.relative_pos b, fun f t ht => ?_⟩
  have he := P.value_eq ht
  rw [a.normalized.value_eq, b.normalized.value_eq] at he
  rw [Units.val_div_eq_div_val, div_mul_eq_mul_div]
  exact (eq_div_iff a.ratio.ne_zero).mpr ((mul_comm _ _).trans he.symm)

namespace JordanSlice.GermTransport

variable {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ} (R : J.GermTransport A D .ordinary)

/-- It suffices to control the sign of the scalar when the chosen label
returns to itself. -/
def PositiveTranslates (d : LocalDescendant q x k) (D : DistributionBasis ζ S U)
    (i : ↥(D.ΓunipAt k)) : Prop :=
  ∀ g : localLifts q x, ∃ (b : ↥(D.ΓunipAt k)) (z : ℂˣ),
    (b = i → 0 < (z : ℂ).re) ∧ ∀ f t, ConjugateTest (d.testValues U) g f t →
      D.invariant i.val t = (z : ℂ) * D.invariant b.val f

private theorem weighted_sum_ne_zero {C I W : Type*} [Fintype C] [One C]
    [AddCommGroup W] [Module ℂ W] (E : I → W) (hi : LinearIndependent ℂ E)
    (i : I) (b : C → I) (z : C → ℂˣ) (h1 : b 1 = i)
    (hz : ∀ c, b c = i → 0 < (z c : ℂ).re) :
    (∑ c, (z c : ℂ) • E (b c)) ≠ 0 := by
  intro he
  have h : (∑ c, Finsupp.single (b c) (z c : ℂ)) = 0 := by
    apply hi.finsuppLinearCombination_injective
    simpa only [map_sum, Finsupp.linearCombination_single, map_zero] using he
  have ht := congrArg Complex.re (DFunLike.congr_fun h i)
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Complex.re_sum,
    Finsupp.zero_apply, Complex.zero_re] at ht
  apply (ne_of_gt _ ) ht
  apply Finset.sum_pos'
  · intro c _
    by_cases hc : b c = i
    · rw [ite_eq_left hc]
      exact (hz c hc).le
    · rw [ite_eq_right hc, Complex.zero_re]
  · refine ⟨1, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left h1]
    exact hz 1 h1

theorem nonzero_of_positive (htest : ∀ g f, ∃ t, ConjugateTest (d.testValues U) g f t)
    {i : ↥(D.ΓunipAt k)} (hp : PositiveTranslates d D i) : R.ordinary i ≠ 0 := by
  let _ := Fintype.ofFinite (LocalRationalComponents x)
  choose g hg using localLiftProjection_surjective q x
  have chooseAt (c : LocalRationalComponents x) :
      ∃ (b : ↥(D.ΓunipAt k)) (z : ℂˣ), (c = 1 → b = i) ∧ (b = i → 0 < (z : ℂ).re) ∧
        ∀ f t, ConjugateTest (d.testValues U) (g c) f t →
          D.invariant i.val t = (z : ℂ) * D.invariant b.val f := by
    by_cases hc : c = 1
    · refine ⟨i, 1, fun _ => rfl, by simp, fun f t ht => ?_⟩
      rw [Units.val_one, one_mul]
      exact (R.inner ((hg c).trans hc) i ht).symm
    obtain ⟨b, z, hz, he⟩ := hp (g c)
    exact ⟨b, z, fun h => (hc h).elim, hz, he⟩
  choose b z h1 hz he using chooseAt
  intro hzero
  apply weighted_sum_ne_zero _ (D.independent_invariantUnipAt k) i b z (h1 1 rfl) hz
  apply LinearMap.ext
  intro t
  obtain ⟨f, v, hv, hft⟩ := R.lift t
  obtain ⟨u, rfl, hu⟩ := (show d.RationalMean t v from hv)
  have hall (c : LocalRationalComponents x) :
      (z c : ℂ) * D.invariant (b c).val t = D.invariant i.val (u c) := by
    obtain ⟨l, hl, htl⟩ := hu c
    obtain ⟨s, hs⟩ := htest (g c) t
    have hk : (g c)⁻¹ * l ∈ (localLiftProjection q x).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hg, hl, inv_mul_cancel]
    rw [← he c t s hs]
    apply R.inner hk i
    intro y
    rw [htl, hs, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left]
  have h : D.invariant i.val (componentMean u) = 0 :=
    (R.transport_eval (E := D.invariant i.val) (Set.mem_range_self (f := D.invariantUnipAt k) i)
      hft).symm.trans (DFunLike.congr_fun hzero f)
  rw [componentMean, map_smul, smul_eq_mul, map_sum] at h
  have hn : (Fintype.card (LocalRationalComponents x) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [LinearMap.sum_apply]
  exact (Finset.sum_congr rfl fun c _ => hall c).trans ((mul_eq_zero.mp h).resolve_left (inv_ne_zero hn))

/-- For orbital labels the measures provide positivity. It remains to
check the other unipotent coordinates and closure of the tests. -/
theorem conjugateLines_of_ratios (h : RepresentativeRatios D k V)
    (htest : ∀ g f, ∃ t, ConjugateTest (d.testValues U) g f t)
    (hn : ∀ i : ↥(D.ΓunipAt k), i.val ∉ Set.range D.orbital → PositiveTranslates d D i) :
    R.ConjugateLines := by
  have hp (i : ↥(D.ΓunipAt k)) : PositiveTranslates d D i := by
    by_cases hi : i.val ∈ Set.range D.orbital
    · intro g
      obtain ⟨b, z, _, hz, he⟩ := h.translate d g i hi
      exact ⟨b, z, hz, he⟩
    exact hn i hi
  refine ⟨htest, fun g i => ?_, fun i => R.nonzero_of_positive htest (hp i)⟩
  obtain ⟨b, z, _, he⟩ := hp i g
  exact ⟨b, z, he⟩

end JordanSlice.GermTransport
end Langlands.Stabilization.Geometric.Descent
