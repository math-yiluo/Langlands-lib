import Langlands.Stabilization.Geometric.LocalAuxiliaryRepresentative
import Langlands.Stabilization.Geometric.LocalCentralSection

/-! # Realizing compact stable orbital values modulo the full centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Classical Pointwise

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight.FullCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local HarishChandraSchwartz TraceFormula.Ordinary
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : StableSpace F}
  {B A : Type} [AddCommGroup B] [AddCommGroup A]
  {H : AuxiliaryHeight Y B} {D : HeightChart (rationalPoints Y.J) A}
  (C : FullCentre Y) (h : H.HeightComparison D)

/-- Compactness in the full chart on the inverse image of the prescribed centre. -/
def CompactFibres (D : HeightChart (rationalPoints Y.J) A) : Prop :=
  ∀ a : A, IsCompact ((C.lifts : Set (rationalPoints Y.J)) ∩
    (fun x => D.linear (Additive.ofMul x)) ⁻¹' {a})

theorem compact_zero (hc : C.CompactFibres D) :
    IsCompact {z : C.lifts | D.linear (Additive.ofMul z.val) = 0} := by
  rw [Subtype.isCompact_iff]
  convert hc 0 using 1
  ext x
  exact ⟨fun ⟨z, hz, he⟩ => he ▸ And.intro z.property hz, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩

/-- The regular set is preserved by translations and its data transform by
    the inverse character. -/
structure RegularData (J : Set (Regular Y.φ)) (E : Regular Y.φ → ℂ) : Prop where
  shift_mem : ∀ (z : C.lifts) (p : Regular Y.φ), p ∈ J → C.shift z p ∈ J
  law : ∀ (z : C.lifts) (p : Regular Y.φ), p ∈ J → E (C.shift z p) = (C.ζ z : ℂ)⁻¹ * E p

variable [CharZero F] {J : Set (Regular Y.φ)} {E : Regular Y.φ → ℂ} {T : Set B}

include h in
theorem average_on_section (smooth : IsLocallyConstant C.ζ) (hc : C.CompactFibres D)
    (he : C.RegularData J E) (f : Y.E.testSpace Y.S.χ)
    (hf : ∀ p ∈ J, H.chart.height p.val ∈ T → Y.tests.orbital p f = E p) :
    ∃ g : Y.E.testSpace Y.S.χ,
      (∀ z : C.lifts, H.chart.linear (Additive.ofMul z.val) = 0 →
        ∀ x, (C.ζ z : ℂ) * g.val (z.val * x) = g.val x) ∧
      ∀ p ∈ J, H.chart.height p.val ∈ T → Y.tests.orbital p g = E p := by
  have hm : f.val ∈ H.tests := by
    refine ⟨auxiliary_uniform (Y := Y) f, fun b => ?_⟩
    rw [H.slice_eq_cut]
    exact (H.parameter.cut (H.loc.isClopen_fiber b) f).property
  have hfin := C.finite_orbit h smooth (C.compact_zero hc) ⟨_, hm⟩
  let s := hfin.toFinset
  have hs : ∀ i, i ∈ s ↔ i ∈ centralTwist.orbit H.chart C.ζ f.val := fun i => hfin.mem_toFinset
  have hn : s.Nonempty := ⟨_, (hs _).mpr ⟨1, by simp, rfl⟩⟩
  have ht (i) (hi : i ∈ s) : ∃ k : Y.E.testSpace Y.S.χ, k.val = i ∧
      ∀ p ∈ J, H.chart.height p.val ∈ T → Y.tests.orbital p k = E p := by
    obtain ⟨z, hz, rfl⟩ := (hs i).mp hi
    let w : centralPoints Y.J := ⟨z.val, C.central z.property⟩
    refine ⟨(C.ζ z : ℂ) • CentralTranslation.stable Y w f, rfl, fun p hp hu => ?_⟩
    have hu' : H.chart.height (C.shift z p).val ∈ T := by
      change H.chart.linear (Additive.ofMul z.val) = 0 at hz
      change H.chart.height (z.val * p.val) ∈ T
      rwa [height_mul_left, hz, add_zero]
    calc
      _ = (C.ζ z : ℂ) * Y.tests.orbital p (CentralTranslation.stable Y w f) :=
        map_smul (Y.tests.orbital p) (C.ζ z : ℂ) _
      _ = (C.ζ z : ℂ) * Y.tests.orbital (C.shift z p) f :=
        congrArg ((C.ζ z : ℂ) * ·) (CentralTranslation.stable_orbital Y w p f).symm
      _ = E p := by rw [hf _ (he.shift_mem z p hp) hu', he.law z p hp,
          mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]
  choose! k hk hv using ht
  refine ⟨(s.card : ℂ)⁻¹ • ∑ i ∈ s, k i, ?_, fun p hp hu => ?_⟩
  · intro z hz
    have eq : ((s.card : ℂ)⁻¹ • ∑ i ∈ s, k i : Y.E.testSpace Y.S.χ).val =
        (s.card : ℂ)⁻¹ • ∑ i ∈ s, i := by
      rw [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_congr rfl hk]
    rw [eq]
    exact congrFun (centralTwist.average_fixed H.chart C.ζ hs z hz)
  · erw [map_smul (Y.tests.orbital p), map_sum (Y.tests.orbital p),
      Finset.sum_congr rfl (fun i hi => hv i hi p hp hu), Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    simp [Nat.ne_of_gt (Finset.card_pos.mpr hn)]

variable [TotallyDisconnectedSpace (rationalPoints Y.J)]

/-- Stable values of one compact test modulo the full centre. -/
def compactOrbital (h : H.HeightComparison D) : Submodule ℂ H.orbital :=
  LinearMap.range ((C.values h).comp (Submodule.inclusion (centralCompact_le_centralAc D C.lifts C.ζ)))

omit [CharZero F] in
theorem compactOrbital_le : C.compactOrbital h ≤ C.orbital h := by
  rintro u ⟨g, rfl⟩
  exact ⟨⟨g.val, centralCompact_le_centralAc D C.lifts C.ζ g.property⟩, rfl⟩

omit [CharZero F] in
theorem eval_on_section (g : C.tests D) (f : Y.E.testSpace Y.S.χ)
    (eq : ∀ x, H.chart.height x ∈ T → g.val.val x = f.val x)
    (p : Regular Y.φ) (hp : H.chart.height p.val ∈ T) :
    H.eval p (C.values h g) = Y.tests.orbital p f := by
  rw [C.eval_values h]
  let b := H.chart.height p.val
  have hs : C.slice h g p = H.parameter.cut (H.loc.isClopen_fiber b) f := by
    apply Subtype.ext
    rw [← H.slice_eq_cut]
    funext x
    change HeightChart.point b (H.chart.height x) * g.val.val x =
      HeightChart.point b (H.chart.height x) * f.val x
    unfold HeightChart.point
    split
    · next hx => rw [eq x (hx.symm ▸ hp)]
    · simp
  rw [hs]
  have hb : H.height (H.parameter.index p) = b := (H.factors p.val).symm
  exact (H.parameter.eval_project (H.loc.isClopen_fiber b) (Y.tests.classOf f) p).trans
    (ite_eq_left hb)

/-- A compact auxiliary test prescribing the values just on a section
    suffices for compact realization modulo the full centre. -/
theorem realize_compact (smooth : IsLocallyConstant C.ζ) (hc : C.CompactFibres D)
    (t : HeightSection H.chart C.lifts T) (he : C.RegularData J E)
    (y : Y.tests.Q) (hy : ∀ p ∈ J, H.chart.height p.val ∈ T → Y.tests.eval p y = E p) :
    ∃ u ∈ C.compactOrbital h, ∀ p ∈ J, H.eval p u = E p := by
  obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective y
  obtain ⟨k, fix, hk⟩ := C.average_on_section h smooth hc he f hy
  obtain ⟨K, hK⟩ := auxiliary_uniform (Y := Y) k
  have hc' : C.lifts ≤ Subgroup.center (rationalPoints Y.J) := fun _ hz =>
    Subgroup.mem_center_iff.mpr fun x => (SimultaneousTransfer.commute_of_mem_center (C.central hz) x).eq.symm
  have hs : HasCompactSupportModulo C.lifts k.val := by
    obtain ⟨L, hL, hl⟩ := kernel_support (Y := Y) k
    refine ⟨L, hL, ?_⟩
    intro x hx
    obtain ⟨a, ha, b, hb, e⟩ := hl hx
    refine ⟨a, ?_, b, hb, e⟩
    change Y.E.project a ∈ C.Z
    rw [MonoidHom.mem_ker.mp ha]
    exact C.Z.one_mem
  obtain ⟨g, hg⟩ := t.centralCompact_extension C.ζ D hc hc' hK hs fix
  let G : C.tests D := ⟨g.val, centralCompact_le_centralAc D C.lifts C.ζ g.property⟩
  refine ⟨C.values h G, ⟨g, rfl⟩, fun p hp => ?_⟩
  obtain ⟨z, hz⟩ := t.covers p.val
  have hz' := he.shift_mem z p hp
  have hv := (C.eval_on_section h G k hg (C.shift z p) hz).trans (hk _ hz' hz)
  have hu := C.equivariant h ⟨C.values h G, ⟨G, rfl⟩⟩ z p
  exact mul_left_cancel₀ (inv_ne_zero (Circle.coe_ne_zero _))
    (hu.symm.trans (hv.trans (he.law z p hp)))

end Langlands.Stabilization.Geometric.AuxiliaryHeight.FullCentre
