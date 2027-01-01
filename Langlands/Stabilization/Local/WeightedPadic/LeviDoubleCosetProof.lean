import Langlands.Stabilization.Local.WeightedPadic.LeviDoubleCoset
import Langlands.Stabilization.Local.WeightedPadic.GradedJacquetRealization
import Langlands.BruhatTits.Unipotent.CocharacterContraction

/-! # Comparing transporters of Levi subgroups in a parabolic double coset -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

section Group
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {H U V : Subgroup G}

private structure Radical (H U : Subgroup G) : Prop where
  closed : IsClosed (U : Set G)
  norm : H ≤ Subgroup.normalizer U
  contracts : ∃ z ∈ H, (∀ m ∈ H, m * z = z * m) ∧
    ∀ a ∈ U, Tendsto (fun k : ℕ => z ^ k * a * (z ^ k)⁻¹) atTop (𝓝 1)

omit [IsTopologicalGroup G] in
private theorem Radical.trivial (h : Radical H U) {a : G} (ha : a ∈ U) (haH : a ∈ H) :
    a = 1 := by
  obtain ⟨z, _, hz, hcon⟩ := h.contracts
  have he (k : ℕ) : z ^ k * a * (z ^ k)⁻¹ = a := by
    rw [((show Commute a z from hz a haH).pow_right k).eq.symm, mul_inv_cancel_right]
  exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [he] using hcon a ha)

/-- A product of two radical elements normalizing the common Levi centralizes it. -/
private theorem fix_levi (hU : Radical H U) (hV : Radical H V)
    {a b : G} (ha : a ∈ U) (hb : b ∈ V) (hn : a * b ∈ Subgroup.normalizer H)
    {z : G} (hz : z ∈ H) : a * b * z = z * (a * b) := by
  let c := a * b * z * (a * b)⁻¹
  have hcm : c ∈ H := (Subgroup.mem_normalizer_iff.mp hn z).mp hz
  obtain ⟨w, hw, hwc, hcon⟩ := hV.contracts
  have he (k : ℕ) : w ^ k * b * (w ^ k)⁻¹ * z * (w ^ k * b * (w ^ k)⁻¹)⁻¹ * c⁻¹ ∈ U := by
    have heq : w ^ k * b * (w ^ k)⁻¹ * z * (w ^ k * b * (w ^ k)⁻¹)⁻¹ * c⁻¹ =
        w ^ k * (a⁻¹ * (c * a * c⁻¹)) * (w ^ k)⁻¹ := by
      have hz' := ((show Commute z w from hwc z hz).pow_right k).eq
      have hc' := ((show Commute c w from hwc c hcm).pow_right k).eq
      calc
        _ = w ^ k * (b * ((w ^ k)⁻¹ * z * w ^ k) * b⁻¹ * ((w ^ k)⁻¹ * c * w ^ k)⁻¹) *
              (w ^ k)⁻¹ := by group
        _ = w ^ k * (b * z * b⁻¹ * c⁻¹) * (w ^ k)⁻¹ := by
          rw [mul_assoc _ z, hz', inv_mul_cancel_left, mul_assoc _ c, hc', inv_mul_cancel_left]
        _ = _ := by dsimp [c]; group
    rw [heq]
    exact (Subgroup.mem_normalizer_iff.mp (hU.norm (H.pow_mem hw k)) _).mp
      (U.mul_mem (U.inv_mem ha) ((Subgroup.mem_normalizer_iff.mp (hU.norm hcm) _).mp ha))
  have hlim := ((hcon b hb).mul_const z |>.mul (hcon b hb).inv).mul_const c⁻¹
  have hm := hU.closed.mem_of_tendsto hlim (Eventually.of_forall he)
  simp only [one_mul, inv_one, mul_one, SetLike.mem_coe] at hm
  have hzc : z = c := mul_inv_eq_one.mp (hU.trivial hm (H.mul_mem hz (H.inv_mem hcm)))
  exact (mul_inv_eq_iff_eq_mul.mp hzc.symm)

private theorem normalizing_product (hU : Radical H U) (hV : Radical H V)
    {a b : G} (ha : a ∈ U) (hb : b ∈ V) (hn : a * b ∈ Subgroup.normalizer H) :
    a * b = 1 := by
  obtain ⟨z, hz, _, hcon⟩ := hU.contracts
  have hfix : Commute (a * b) z := fix_levi hU hV ha hb hn hz
  have hm : a * b ∈ V := by
    have hlim := (hcon a ha).inv.mul_const (a * b)
    rw [inv_one, one_mul] at hlim
    apply hV.closed.mem_of_tendsto hlim
    apply Eventually.of_forall
    intro k
    have he : (z ^ k * a * (z ^ k)⁻¹)⁻¹ * (a * b) = z ^ k * b * (z ^ k)⁻¹ := by
      calc
        _ = (z ^ k * a * (z ^ k)⁻¹)⁻¹ * (z ^ k * (a * b) * (z ^ k)⁻¹) := by
          rw [← (hfix.pow_right k).eq, mul_inv_cancel_right]
        _ = _ := by group
    rw [he]
    exact (Subgroup.mem_normalizer_iff.mp (hV.norm (H.pow_mem hz k)) _).mp hb
  obtain ⟨w, hw, _, hcon'⟩ := hV.contracts
  have hfix' : Commute (a * b) w := fix_levi hU hV ha hb hn hw
  have he (k : ℕ) : w ^ k * (a * b) * (w ^ k)⁻¹ = a * b := by
    rw [← (hfix'.pow_right k).eq, mul_inv_cancel_right]
  exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [he] using hcon' _ hm)

omit [IsTopologicalGroup G] [T2Space G] in
private theorem Radical.transport (h : Radical H U) (e : G ≃* G)
    (he : Continuous e) (he' : Continuous e.symm)
    (heH : ∀ g, g ∈ V ↔ e g ∈ H) : Radical V (U.comap e.toMonoidHom) := by
  refine ⟨h.closed.preimage he, ?_, ?_⟩
  · intro v hv
    apply Subgroup.mem_normalizer_iff.mpr
    intro g
    change e g ∈ U ↔ e (v * g * v⁻¹) ∈ U
    rw [map_mul, map_mul, map_inv]
    exact Subgroup.mem_normalizer_iff.mp (h.norm ((heH v).mp hv)) _
  obtain ⟨z, hz, hc, hcon⟩ := h.contracts
  refine ⟨e.symm z, (heH _).mpr (by simpa using hz), ?_, ?_⟩
  · intro m hm
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply, hc _ ((heH m).mp hm)]
  intro a ha
  have hlim := (he'.tendsto 1).comp (hcon (e a) ha)
  simpa only [Function.comp_def, map_mul, map_pow, map_inv, map_one, e.symm_apply_apply] using hlim

omit [T2Space G] [IsTopologicalGroup G] [TopologicalSpace G] in
private theorem normalizer_mul {m n l : G} (hm : m ∈ H) (hn : n ∈ Subgroup.normalizer H)
    (hl : l ∈ H) : m⁻¹ * n * l ∈ Subgroup.normalizer H :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _ (H.le_normalizer (H.inv_mem hm)) hn)
    (H.le_normalizer hl)

private theorem reduce_product {J : Subgroup G} {x y p q m l a b : G}
    (hU : Radical H U) (hV : Radical J V) (heH : ∀ g, g ∈ H ↔ x⁻¹ * g * x ∈ J)
    (hn : y * x⁻¹ ∈ Subgroup.normalizer H) (he : y = p * x * q)
    (hp : p = m * a) (hq : q⁻¹ = l * b) (hm : m ∈ H) (hl : l ∈ J)
    (ha : a ∈ U) (hb : b ∈ V) : y * x⁻¹ ∈ H := by
  let e : G ≃* G := MulAut.conj x⁻¹
  have hconj (g : G) : e g = x⁻¹ * g * x := by
    simp only [e, MulAut.conj_apply, inv_inv]
  have hr : Radical H (V.comap e.toMonoidHom) := by
    apply hV.transport
    · exact IsTopologicalGroup.continuous_conj x⁻¹
    · exact (continuous_const_mul (x⁻¹)⁻¹).mul_const x⁻¹
    · intro g
      rw [hconj, heH]
  have hb' : x * b⁻¹ * x⁻¹ ∈ V.comap e.toMonoidHom := by
    change e (x * b⁻¹ * x⁻¹) ∈ V
    rw [hconj, show x⁻¹ * (x * b⁻¹ * x⁻¹) * x = b⁻¹ by group]
    exact V.inv_mem hb
  have hl' : x * l * x⁻¹ ∈ H := by
    rw [heH, show x⁻¹ * (x * l * x⁻¹) * x = l by group]
    exact hl
  have heq : a * (x * b⁻¹ * x⁻¹) = m⁻¹ * (y * x⁻¹) * (x * l * x⁻¹) := by
    rw [he, hp, inv_eq_iff_eq_inv.mp hq]
    group
  have hn' : a * (x * b⁻¹ * x⁻¹) ∈ Subgroup.normalizer H := by
    rw [heq]
    exact normalizer_mul hm hn hl'
  have h1 := normalizing_product hU hr ha hb' hn'
  rw [heq] at h1
  rw [show y * x⁻¹ = m * (x * l * x⁻¹)⁻¹ from
    inv_mul_eq_iff_eq_mul.mp (eq_inv_of_mul_eq_one_left h1)]
  exact H.mul_mem hm (H.inv_mem hl')

end Group

open Langlands.AlgebraicGeometry.PointTopology InducedSections
open Aubert.General.RationalPointFamily

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M L N : SourceSpace F}
  (C : SourceLevi M L) (D : SourceLevi M N)

private abbrev embedded := C.L.chart.i.toMonoidHom.range

open GroupScheme.Dynamic in
private theorem radical_chart : Radical (embedded C) C.L.chart.U := by
  let P := C.L
  obtain ⟨ψ, _, _, hp⟩ := P.exists_invariantCocharacter
  let χ := ψ ≫ P.levi ≫ P.incl
  have hr := range_comp_radical_eq_unipotent_of_reductive P.reductive χ P.incl hp
    P.radical P.unipotent.1
  have hu : C.L.chart.U = (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) := P.range.trans
    (congrArg (fun H : SubgroupFunctor M.G => H.carrier (Over.mk (𝟙 _))) hr)
  have hH : embedded C = (centralizer χ).carrier (Over.mk (𝟙 _)) := by
    unfold embedded
    rw [show C.L.chart.i.toMonoidHom = rationalPoints.map (P.levi ≫ P.incl)
      from MonoidHom.ext P.points]
    exact congrArg (fun H : SubgroupFunctor M.G => H.carrier (Over.mk (𝟙 _)))
      (P.leviRepresents ψ hp).2
  refine ⟨C.L.chart.closed, ?_, ?_⟩
  · rw [hu, hH]
    exact centralizer_le_normalizer_unipotent χ _
  rw [hu, hH]
  obtain ⟨z, hz, hc, ht, _⟩ :=
    BruhatTits.DynamicUnipotentContainment.exists_central_contractingPoint (F := F) χ
  refine ⟨z, hz, hc, fun a ha => tendsto_def.mpr fun W hW => ?_⟩
  exact (ht {a} isCompact_singleton (Set.singleton_subset_iff.mpr ha) W hW).mono
    fun _ hn => hn a (Set.mem_singleton a)

private theorem parabolic_factor {p : rationalPoints M.G} (hp : p ∈ parabolic C) :
    ∃ m : rationalPoints L.G, ∃ u ∈ C.L.chart.U, p = C.L.chart.i m * u := by
  let q : parabolic C := ⟨p, hp⟩
  let m := (leviEquiv C).symm ((decomp C).projection q)
  have hm : C.L.chart.i m = ((decomp C).projection q).val := by
    rw [C.L.points]
    exact congrArg Subtype.val ((leviEquiv C).apply_symm_apply _)
  refine ⟨m, (C.L.chart.i m)⁻¹ * p, ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [hm, C.L.range]
  exact (decomp C).projection_inv_mul_mem q

private theorem transport_range {x : rationalPoints M.G} (E : Transport C D x)
    (g : rationalPoints M.G) : g ∈ embedded D ↔ x⁻¹ * g * x ∈ embedded C := by
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨E.f.symm m, ?_⟩
    change C.L.chart.i (E.f.symm m) = x⁻¹ * D.L.chart.i m * x
    have he := E.conjugates (E.f.symm m)
    rw [E.f.apply_symm_apply] at he
    rw [mul_assoc, ← he, inv_mul_cancel_left]
  · rintro ⟨m, hm⟩
    refine ⟨E.f m, ?_⟩
    change C.L.chart.i m = x⁻¹ * g * x at hm
    change D.L.chart.i (E.f m) = g
    suffices D.L.chart.i (E.f m) * x = g * x from mul_right_cancel this
    rw [← E.conjugates, hm]
    group

private theorem normalizes {x y : rationalPoints M.G} (E : Transport C D x)
    (T : Transport C D y) : y * x⁻¹ ∈ Subgroup.normalizer (embedded D) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  rw [transport_range C D E g, transport_range C D T]
  group

/-- Parabolic equivalence of two full transporters is already Levi equivalence. -/
theorem leviDoubleCoset : LeviDoubleCoset := by
  intro F _ _ _ _ _ M L N C D x y E T h
  obtain ⟨p, hp, q, hq, he⟩ := DoubleCoset.eq.mp h
  obtain ⟨m, a, ha, hp'⟩ := parabolic_factor D hp
  obtain ⟨l, b, hb, hq'⟩ := parabolic_factor C ((parabolic C).inv_mem hq)
  have hy := reduce_product (radical_chart D) (radical_chart C) (transport_range C D E)
    (normalizes C D E T) he hp' hq' ⟨m, rfl⟩ ⟨l, rfl⟩ ha hb
  obtain ⟨r, hr⟩ := hy
  exact ⟨r, (eq_mul_inv_iff_mul_eq.mp hr).symm⟩

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
