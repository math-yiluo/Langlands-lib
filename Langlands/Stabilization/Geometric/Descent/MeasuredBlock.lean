import Langlands.Stabilization.Geometric.Descent.RegularSlice
import Langlands.Stabilization.Geometric.Descent.UnipotentLines

/-! # Simultaneous normalization on both sides of an ordinary Jordan slice -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open DistributionBasis.Block JordanSlice.GermTransport

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S} {k : H.Indices S}
    {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {U : GeometricTests ζ S}
    {A : DistributionBasis χ S T} {D : DistributionBasis ζ S U}
    {d : LocalDescendant q x k} {J : JordanSlice d χ ζ}
    {R : J.GermTransport A D .ordinary}
    {p : χ.Part S} {c : χ.SS S} {s : D.Γ → ℂˣ} {w : A.Γ → ℂˣ}

namespace JordanSlice.GermTransport

include R in
/-- A matching mean supplies one pullback per component. Inner test
closure lets us use any lift of that component. -/
theorem lift_tests (h : InnerClosedAt U k) (g : localLifts q x) (t : U.space) :
    ∃ v, ConjugateTest (d.testValues U) g t v := by
  obtain ⟨_, v, hv, _⟩ := R.lift t
  obtain ⟨u, _, hu⟩ := (show d.RationalMean t v from hv)
  obtain ⟨l, hl, ht⟩ := hu (localLiftProjection q x g)
  have hk : l⁻¹ * g ∈ (localLiftProjection q x).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hl, inv_mul_cancel]
  obtain ⟨y, hy⟩ := d.inner_tests U hk
  obtain ⟨f, hf⟩ := h y (u (localLiftProjection q x g))
  have he := (hy _ _).mpr hf
  refine ⟨f, fun a => ?_⟩
  rw [he, ht, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left]

theorem rescaleDescendant_span (R : J.GermTransport A D .ordinary) (hs : D.FixesRegular s) :
    Submodule.span ℂ (Set.range (R.rescaleDescendant hs).ordinary) =
      Submodule.span ℂ (Set.range R.ordinary) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    rw [R.rescaleDescendant_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  · apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    have h : (R.rescaleDescendant hs).ordinary b ∈
        Submodule.span ℂ (Set.range (R.rescaleDescendant hs).ordinary) :=
      Submodule.subset_span (Set.mem_range_self _)
    rw [R.rescaleDescendant_apply] at h
    have hm := Submodule.smul_mem _ (((s b.val)⁻¹ : ℂˣ) : ℂ) h
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at hm
    exact hm

end JordanSlice.GermTransport

namespace LocalOrbitalMatch

variable {a : χ.OrbitalClass S} (M : LocalOrbitalMatch R a)

/-- Change only the descendant label normalization. -/
def rescaleDescendant (hs : D.FixesRegular s) : LocalOrbitalMatch (R.rescaleDescendant hs) a where
  y := M.y
  b := M.b
  unipotent := M.unipotent
  m := M.m
  n := M.n
  c := M.c
  r := M.r * (s M.label.val)⁻¹
  z := M.z
  ambient := M.ambient
  descendant := D.rescale_ratio s M.descendant
  matching f t ht := by
    apply M.matching f t
    rw [← J.germ_eq_iff_integral .ordinary R.ambient R.descendant]
    exact ((J.germ_eq_iff_integral .ordinary (R.rescaleDescendant hs).ambient
      (R.rescaleDescendant hs).descendant f t).mpr ht).trans
        (JordanSlice.rescale_descendant hs t)

theorem rescaleDescendant_scale (hs : D.FixesRegular s) :
    (M.rescaleDescendant hs).scale = M.scale * s M.label.val := by
  change M.c / (M.z * (M.r * (s M.label.val)⁻¹)) = M.c / (M.z * M.r) * s M.label.val
  rw [← mul_assoc, ← div_eq_mul_inv, div_div_eq_mul_div, mul_div_right_comm]

end LocalOrbitalMatch

/-- Local hypotheses before fixing either the singular orbital scales or
the permutation normalization of the descendant. -/
structure MeasuredBlock (R : J.GermTransport A D .ordinary) (p : χ.Part S) (c : χ.SS S) : Prop where
  orbit : c.val = q.globalKernel.orbit (q.globalKernel.domain S) j J.s.val
  inner : InnerClosedAt U k
  ratios : ∃ V : H.UnipotentRepresentatives S, RepresentativeRatios D k V
  other : ∀ i : ↥(D.ΓunipAt k), i.val ∉ Set.range D.orbital → PositiveTranslates d D i
  tests : J.TestSpan A D p c
  measures : ∀ a, (A.orbital a).1 = p → A.semisimple (A.orbital a) = c →
    ∃ M : LocalOrbitalMatch R a, ∀ δ : χ.RegularStableClass S, a ∈ δ.orbits → M.c = M.z * M.r

namespace MeasuredBlock

variable (I : MeasuredBlock R p c)

include I in
theorem lines (hs : D.FixesRegular s) (hid : FixesIdentity D k s) :
    (R.rescaleDescendant hs).OrbitalLines p c := by
  refine ⟨(R.rescaleDescendant_span hs).trans (R.testSpan_iff.mp I.tests), fun a hp hc => ?_⟩
  obtain ⟨M, hM⟩ := I.measures a hp hc
  refine ⟨(M.rescaleDescendant hs).scale, fun δ ha => ?_,
    (M.rescaleDescendant hs).label, (M.rescaleDescendant hs).scaled.symm⟩
  rw [M.rescaleDescendant_scale, show s M.label.val = 1 from hid M.b (M.identity_of_regular ha),
    mul_one]
  exact div_eq_one.mpr (hM δ ha)

include I in
theorem unique_ambient (hs : D.FixesRegular s) (hid : FixesIdentity D k s)
    (h : ConjugationCompatible (d.testValues U) ((D.rescale s).invariantUnipAt k)) :
    ∃! w : A.Γ → ℂˣ, SupportedAt A p c w ∧ ∃ hw : A.FixesRegular w,
      ((R.rescaleDescendant hs).rescale hw).BlockInput p c :=
  (orbitalLines_iff h I.orbit).mp (I.lines hs hid)

include I in
theorem normalize :
    ∃ s : D.Γ → ℂˣ, (∀ i ∉ D.ΓunipAt k, s i = 1) ∧ FixesIdentity D k s ∧
      ConjugationCompatible (d.testValues U) ((D.rescale s).invariantUnipAt k) ∧
      ∃ hs : D.FixesRegular s,
        ∃! w : A.Γ → ℂˣ, SupportedAt A p c w ∧ ∃ hw : A.FixesRegular w,
          ((R.rescaleDescendant hs).rescale hw).BlockInput p c := by
  obtain ⟨_, h⟩ := I.ratios
  have hl := R.conjugateLines_of_ratios h (R.lift_tests I.inner) I.other
  obtain ⟨s, hu, hid, hs, hc⟩ := hl.normalize_identity
  exact ⟨s, hu, hid, hc, hs, I.unique_ambient hs hid hc⟩

theorem ratio {a : χ.OrbitalClass S} (M : LocalOrbitalMatch R a)
    (hp : (A.orbital a).1 = p) (hc : A.semisimple (A.orbital a) = c)
    (hs : D.FixesRegular s) (hw : A.FixesRegular w)
    (B : ((R.rescaleDescendant hs).rescale hw).BlockInput p c) :
    let L := B.block.install
    w (A.orbital a) = M.scale * s M.label.val ∧
      (assemble L).invariant ((assemble L).orbital a) = (s M.label.val : ℂ) • R.ordinary M.label ∧
      (assemble L).OrbitalRatio a M.m (M.z * (M.r * (s M.label.val)⁻¹)) := by
  intro L
  have hn := (blockInput_iff B.compatible B.orbit hw).mp B
  have he := (M.rescaleDescendant hs).scale_eq B.compatible hn hp hc
  have hm := (M.rescaleDescendant hs).assembled B.compatible hn hp hc L
  exact ⟨he.trans (M.rescaleDescendant_scale hs),
    hm.1.trans (R.rescaleDescendant_apply hs M.label), hm.2⟩

end MeasuredBlock
end Langlands.Stabilization.Geometric.Descent
