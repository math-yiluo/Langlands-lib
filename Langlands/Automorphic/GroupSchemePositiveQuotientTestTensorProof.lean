import Langlands.Automorphic.GroupSchemePositiveQuotientSmoothnessProof
import Langlands.Automorphic.GroupSchemePositiveQuotientTestTensorStatement
import Langlands.Global.FiniteAdelicGroupCompactOpen
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Finite coset expansion of compactly supported positive quotient tests -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Set Topology
open scoped BigOperators CategoryTheory.MonObj CompactlySupported ContDiff Manifold

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.HarmonicAnalysis

private theorem exists_right_level {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (b : SchwartzBruhat H) :
    ∃ R : OpenSubgroup H, ∀ k ∈ R, ∀ y, b (y * k) = b y := by
  let R : Subgroup H :=
    { carrier := {k | ∀ y, b (y * k) = b y}
      one_mem' := by simp
      mul_mem' := by
        intro k l hk hl y
        rw [← mul_assoc, hl, hk]
      inv_mem' := by
        intro k hk y
        simpa using (hk (y * k⁻¹)).symm }
  refine ⟨⟨R, ?_⟩, fun _ hk => hk⟩
  let U : Set (H × H) := {z | b (z.2 * z.1) = b z.2}
  have hU : IsOpen U :=
    ((b.locallyConstant.comp_continuous (continuous_snd.mul continuous_fst)).prodMk
      (b.locallyConstant.comp_continuous continuous_snd)) {z : ℂ × ℂ | z.1 = z.2}
  have hsub : ({1} : Set H) ×ˢ tsupport (b : H → ℂ) ⊆ U := by
    rintro ⟨k, y⟩ ⟨hk, _⟩
    obtain rfl := Set.mem_singleton_iff.mp hk
    simp [U]
  obtain ⟨V, W, hV, _, honeV, hW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton b.hasCompactSupport hU hsub
  have hone : (1 : H) ∈ V := honeV (by simp)
  have hInv : IsOpen ((fun k : H => k⁻¹) ⁻¹' V) := hV.preimage continuous_inv
  apply R.isOpen_of_mem_nhds (g := 1)
  refine Filter.mem_of_superset ((hV.inter hInv).mem_nhds ⟨hone, by simpa using hone⟩) ?_
  rintro k ⟨hk, hkinv⟩ y
  by_cases hy : y ∈ tsupport (b : H → ℂ)
  · exact hVW (show (k, y) ∈ V ×ˢ W from ⟨hk, hW hy⟩)
  · have hy0 : b y = 0 := image_eq_zero_of_notMem_tsupport hy
    by_cases hyk : y * k ∈ tsupport (b : H → ℂ)
    · have h := hVW (show (k⁻¹, y * k) ∈ V ×ˢ W from ⟨hkinv, hW hyk⟩)
      change b (y * k * k⁻¹) = b (y * k) at h
      simpa using h.symm
    · exact (image_eq_zero_of_notMem_tsupport hyk).trans hy0.symm

private theorem exists_left_level {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (b : SchwartzBruhat H) :
    ∃ L : OpenSubgroup H, ∀ k ∈ L, ∀ y, b (k * y) = b y := by
  let bInv : SchwartzBruhat H :=
    ⟨fun y => b y⁻¹, b.locallyConstant.comp_continuous continuous_inv,
      b.hasCompactSupport.comp_homeomorph (Homeomorph.inv H)⟩
  obtain ⟨L, hL⟩ := exists_right_level bInv
  refine ⟨L, fun k hk y => ?_⟩
  simpa [bInv] using hL k⁻¹ (L.inv_mem hk) y⁻¹

private def cosetIndicator {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (L : OpenSubgroup H) (hL : IsCompact (L : Set H))
    (q : H ⧸ L.toSubgroup) : SchwartzBruhat H := by
  let Q := H ⧸ L.toSubgroup
  letI : DiscreteTopology Q := QuotientGroup.discreteTopology L.isOpen
  let p : H → Q := QuotientGroup.mk
  let C : Set H := {y | p y = q}
  have hC : IsClopen C :=
    (isClopen_discrete ({q} : Set Q)).preimage QuotientGroup.continuous_mk
  let b := LocallyConstant.charFn ℂ hC
  have hEq : C = (fun k : H => q.out * k) '' (L : Set H) := by
    ext y
    constructor
    · intro hy
      change p y = q at hy
      have hk : q.out⁻¹ * y ∈ L.toSubgroup :=
        QuotientGroup.eq.mp ((Quotient.out_eq q).trans hy.symm)
      exact ⟨_, hk, mul_inv_cancel_left _ _⟩
    · rintro ⟨k, hk, rfl⟩
      change p (q.out * k) = q
      have h : p q.out = p (q.out * k) := QuotientGroup.eq.mpr (by simpa using hk)
      exact h.symm.trans (Quotient.out_eq q)
  have hCompact : IsCompact C := hEq ▸ hL.image (continuous_const.mul continuous_id)
  refine ⟨b, b.isLocallyConstant, hCompact.of_isClosed_subset isClosed_closure ?_⟩
  apply closure_minimal _ hC.isClosed
  intro y hy
  by_contra h
  exact hy ((LocallyConstant.charFn_eq_zero (Y := ℂ) y hC).mpr h)

private theorem cosetIndicator_apply {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (L : OpenSubgroup H) (hL : IsCompact (L : Set H))
    (q : H ⧸ L.toSubgroup) (y : H) :
    cosetIndicator L hL q y =
      Set.indicator {z | (QuotientGroup.mk z : H ⧸ L.toSubgroup) = q} (fun _ => (1 : ℂ)) y :=
  rfl

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1500000 in
/-- A compactly supported quotient test is a sum of smooth slices multiplied by compact-open
coset indicators. Every separated sum of the indicated type has the two finite levels. -/
theorem groupSchemePositiveQuotientTestTensor : GroupSchemePositiveQuotientTestTensorStatement.{u} := by
  intro F _ _ G _ _ d m hsmooth A T i hi _ I _ e hc
  classical
  let := A.chartedSpace
  let := A.lieGroup
  let H := FiniteAdelicGroupPoints F G
  let p := normOneProjection F G T i hi I e hc
  intro D f
  let pullback : AdelicGroupPoints F G → ℂ := (f : normOneSubgroup F G → ℂ) ∘ p
  let IsTest := IsPositiveQuotientTestFunction F G T i hi I e hc f
  obtain ⟨_, _, _, hfib⟩ := groupSchemePositiveQuotientSmoothness F G hsmooth A T i hi I e hc
  have hFinite (k : H) : D (1, k) = p (ofFinite F G k) :=
    normOneProduct_finite F G T i hi I e hc k
  have hSlice (z : normOneSubgroup F G) (a : infiniteNormOneSubgroup F G) :
      normOneInfiniteSlice F G f z a = f (D (((D.symm z).1 * a), (D.symm z).2)) := by
    change f (z * infiniteNormOneInclusion F G a) = _
    conv_lhs =>
      rw [← D.apply_symm_apply z, ← normOneProduct_infinite F G T i hi I e hc a, ← map_mul D]
    change f (D ((D.symm z).1 * a, (D.symm z).2 * 1)) = _
    rw [mul_one]
  have hSmooth :
      (∀ b : H, functionInfiniteSlice F G pullback b ∈ InfinitePlotSmoothFunctions F G) ↔
        ∀ b : H, ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℂ) ∞ (fun x => f (D (x, b))) := by
    constructor
    · intro hs b
      refine ((hfib f).mp hs (D (1, b))).congr fun a => ?_
      rw [hSlice, D.symm_apply_apply]
      simp only [one_mul]
    · intro hs
      apply (hfib f).mpr
      intro z
      refine ((hs (D.symm z).2).comp
        (contMDiff_mul_left (a := (D.symm z).1))).congr ?_
      intro a
      exact hSlice z a
  have hCompact (b : H) : HasCompactSupport (fun x => f (D (x, b))) := by
    have hEmb : IsClosedEmbedding (fun x : infiniteNormOneSubgroup F G => (x, b)) :=
      ⟨isEmbedding_prodMkLeft b, by
        rw [show Set.range (fun x : infiniteNormOneSubgroup F G => (x, b)) =
            Set.univ ×ˢ {b} by
          ext ⟨x, y⟩
          simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff]
          constructor
          · rintro ⟨a, ha⟩
            exact (congrArg Prod.snd ha).symm
          · rintro rfl
            exact ⟨x, rfl⟩]
        exact isClosed_univ.prod isClosed_singleton⟩
    exact f.hasCompactSupport.comp_isClosedEmbedding
      (D.toHomeomorph.isClosedEmbedding.comp hEmb)
  have hCosets (ht : IsTest) :
      ∃ (L : OpenSubgroup H) (S : Finset (H ⧸ L.toSubgroup)),
        IsCompact (L : Set H) ∧
        (∀ q ∈ S,
          HasCompactSupport (fun x => f (D (x, q.out))) ∧
          ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℂ) ∞ (fun x => f (D (x, q.out)))) ∧
        ∀ x y, f (D (x, y)) = ∑ q ∈ S, f (D (x, q.out)) *
          Set.indicator {z | (QuotientGroup.mk z : H ⧸ L.toSubgroup) = q} (fun _ => (1 : ℂ)) y := by
    obtain ⟨⟨_, hs, K, hKo, hK⟩, _⟩ := ht
    let Kc := FiniteAdelicGroupPoints.compactOpenSubgroup F G
    let L : OpenSubgroup H := ⟨K, hKo⟩ ⊓ Kc
    have hL : IsCompact (L : Set H) :=
      (FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup F G).of_isClosed_subset
        L.isClosed (show L ≤ Kc from inf_le_right)
    let Q := H ⧸ L.toSubgroup
    let : DiscreteTopology Q := QuotientGroup.discreteTopology L.isOpen
    let π : H → Q := QuotientGroup.mk
    let projection : normOneSubgroup F G → Q := fun z => π (D.symm z).2
    have hProjection : Continuous projection :=
      QuotientGroup.continuous_mk.comp (continuous_snd.comp D.symm.continuous)
    let hS := (f.hasCompactSupport.image hProjection).finite_of_discrete
    let S := hS.toFinset
    refine ⟨L, S, hL, fun q _ => ⟨hCompact q.out, hSmooth.mp hs q.out⟩, fun x y => ?_⟩
    by_cases hy : π y ∈ S
    · let q := π y
      have hk : q.out⁻¹ * y ∈ L.toSubgroup := QuotientGroup.eq.mp (Quotient.out_eq q)
      have hRight := hK (q.out⁻¹ * y) ((show L ≤ (⟨K, hKo⟩ : OpenSubgroup H) from inf_le_left) hk)
        (pair F G x q.out)
      change f (p (pair F G x q.out * ofFinite F G (q.out⁻¹ * y))) =
        f (p (pair F G x q.out)) at hRight
      rw [ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, mul_inv_cancel_left] at hRight
      rw [Finset.sum_eq_single_of_mem q hy]
      · rw [Set.indicator_of_mem (show y ∈ {z | π z = q} from rfl), mul_one]
        exact hRight
      · intro q' _ hne
        rw [Set.indicator_of_notMem (show y ∉ {z | π z = q'} from Ne.symm hne), mul_zero]
    · rw [Finset.sum_eq_zero (fun q hq => ?_)]
      · apply image_eq_zero_of_notMem_tsupport
        intro h
        exact hy (hS.mem_toFinset.mpr ⟨D (x, y), h, by simp [projection]⟩)
      · have hne : π y ≠ q := fun h => hy (h.symm ▸ hq)
        rw [Set.indicator_of_notMem (show y ∉ {z | π z = q} from hne), mul_zero]
  refine ⟨⟨?_, ?_⟩, hCosets⟩
  · intro ht
    obtain ⟨L, S, hL, hs, heq⟩ := hCosets ht
    let a (q : S) : C_c(infiniteNormOneSubgroup F G, ℂ) :=
      ⟨⟨fun x => f (D (x, q.1.out)),
        f.continuous.comp (D.continuous.comp (continuous_id.prodMk continuous_const))⟩,
        (hs q.1 q.2).1⟩
    let b (q : S) : SchwartzBruhat H := cosetIndicator L hL q.1
    let E := Fintype.equivFin S
    refine ⟨Fintype.card S, a ∘ E.symm, b ∘ E.symm, fun j => (hs _ (E.symm j).2).2, ?_⟩
    intro x y
    calc
      f (D (x, y)) = ∑ q : S, a q x * b q y := by
        let term (q : H ⧸ L.toSubgroup) : ℂ :=
          f (D (x, q.out)) *
            Set.indicator {z | (QuotientGroup.mk z : H ⧸ L.toSubgroup) = q}
              (fun _ => (1 : ℂ)) y
        rw [Finset.univ_eq_attach, heq x y]
        calc
          ∑ q ∈ S, term q = ∑ q ∈ S.attach, term q := (Finset.sum_attach S term).symm
          _ = ∑ q ∈ S.attach, a q x * b q y := by
            refine Finset.sum_congr rfl (fun q _ => ?_)
            exact (congrArg (f (D (x, q.1.out)) * ·) (cosetIndicator_apply L hL q.1 y)).symm
      _ = ∑ j, (a ∘ E.symm) j x * (b ∘ E.symm) j y :=
        (E.symm.sum_comp (fun q : S => a q x * b q y)).symm
  · rintro ⟨n, a, b, ha, heq⟩
    choose R hR using fun j => exists_right_level (b j)
    choose L hL using fun j => exists_left_level (b j)
    let R' := OpenSubgroup.iInfOfFinite R
    let L' := OpenSubgroup.iInfOfFinite L
    have hs : ∀ y : H, ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℂ) ∞ (fun x => f (D (x, y))) := by
      intro y
      have hsummand (j : Fin n) :
          ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℂ) ∞ (fun x => a j x * b j y) := by
        let M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ (b j y)
        refine (M.contMDiff.comp (ha j)).congr (fun x => ?_)
        change a j x * b j y = b j y * a j x
        exact mul_comm _ _
      exact (ContMDiff.sum (t := Finset.univ) fun j _ => hsummand j).congr (fun x => heq x y)
    refine ⟨⟨f.continuous.comp p.continuous, hSmooth.mpr hs, R'.toSubgroup, R'.isOpen, ?_⟩,
      L'.toSubgroup, L'.isOpen, ?_⟩
    · intro k hk g
      obtain ⟨⟨x, y⟩, hg⟩ := D.surjective (p g)
      change f (p (g * ofFinite F G k)) = f (p g)
      rw [map_mul p, ← hg, ← hFinite k, ← map_mul D]
      change f (D (x * 1, y * k)) = f (D (x, y))
      rw [mul_one, heq, heq]
      exact Finset.sum_congr rfl (fun j _ =>
        congrArg (a j x * ·) (hR j k (OpenSubgroup.iInfOfFinite_le R j hk) y))
    · intro k hk g
      obtain ⟨⟨x, y⟩, hg⟩ := D.surjective (p g)
      change f (p (ofFinite F G k * g)) = f (p g)
      rw [map_mul p, ← hg, ← hFinite k, ← map_mul D]
      change f (D (1 * x, k * y)) = f (D (x, y))
      rw [one_mul, heq, heq]
      exact Finset.sum_congr rfl (fun j _ =>
        congrArg (a j x * ·) (hL j k (OpenSubgroup.iInfOfFinite_le L j hk) y))

end Langlands.Automorphic.GroupSchemeFunctions
