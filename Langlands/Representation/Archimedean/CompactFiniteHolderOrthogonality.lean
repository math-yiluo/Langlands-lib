import Langlands.Representation.Archimedean.CompactFiniteHolderPairing
import Langlands.Representation.Archimedean.UnitaryIndexTwoIntertwiner
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Orthogonality of Hölder-integrable coefficients -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate ENNReal InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

open FiniteVectors

variable {G E F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (R : G →* (E →L[ℂ] E)) (S : G →* (F →L[ℂ] F))
  (N : Subgroup G) [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  (μ : Measure N) [μ.IsMulLeftInvariant] [SFinite μ]
  {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q] (e : E) (f : F)

local notation "A" => inverseCoefficientDomain R N μ p e
local notation "B" => inverseCoefficientDomain S N μ q f
local notation "β" => holderCoefficientPairing R S N μ e f
local notation "H" => WithLp 2 (E × F)
local notation "pair" => WithLp.toLp 2
local notation "pairEquiv" => WithLp.prodContinuousLinearEquiv 2 ℂ E F

section Projection

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace E] [CompleteSpace F] in
private def sumAction : Representation ℂ G H where
  toFun g := ((pairEquiv).symm.toContinuousLinearMap.comp
    (((R g).prodMap (S g)).comp (pairEquiv).toContinuousLinearMap)).toLinearMap
  map_one' := by
    ext z
    change pair (R 1 z.fst, S 1 z.snd) = z
    rw [map_one, map_one, one_apply_eq_self, one_apply_eq_self]
    rfl
  map_mul' g h := by
    ext z
    change pair (R (g * h) z.fst, S (g * h) z.snd) =
      pair (R g (R h z.fst), S g (S h z.snd))
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace E] [CompleteSpace F] in
private theorem exists_intertwiner_of_projection
    (huR : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (huS : ∀ g x y, ⟪S g x, S g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (W : Submodule ℂ H) [W.HasOrthogonalProjection]
    (hW : ∀ g z, z ∈ W → pair (R g z.fst, S g z.snd) ∈ W)
    (hvert : ∀ y : F, pair ((0 : E), y) ∈ W → y = 0)
    (x : E) {y : F} (hy : y ≠ 0) (hxy : pair (x, y) ∈ W) :
    ∃ T : E →L[ℂ] F, T ≠ 0 ∧ ∀ g x, T (R g x) = S g (T x) := by
  let j : E →L[ℂ] H := (pairEquiv).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] F))
  let P := W.starProjection
  let T : E →L[ℂ] F := (WithLp.sndL 2 ℂ E F).comp (P.comp j)
  refine ⟨T, ?_, ?_⟩
  · intro hn
    let v : H := pair ((0 : E), y)
    have hv (a : E) : ⟪a, (P v).fst⟫_ℂ = 0 := by
      have he := W.inner_starProjection_left_eq_right (j a) v
      change ⟪P (j a), v⟫_ℂ = ⟪j a, P v⟫_ℂ at he
      have ht : (P (j a)).snd = 0 :=
        congrArg (fun L : E →L[ℂ] F => L a) hn
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at he
      change ⟪(P (j a)).fst, (0 : E)⟫_ℂ + ⟪(P (j a)).snd, y⟫_ℂ =
        ⟪a, (P v).fst⟫_ℂ + ⟪(0 : F), (P v).snd⟫_ℂ at he
      simpa only [ht, inner_zero_right, inner_zero_left, zero_add, add_zero] using he.symm
    have hf : (P v).fst = 0 := inner_self_eq_zero.mp (hv (P v).fst)
    have hs : (P v).snd = 0 := by
      apply hvert
      have hp := W.starProjection_apply_mem v
      have he : pair ((0 : E), (P v).snd) = P v :=
        (WithLp.equiv 2 (E × F)).injective (Prod.ext hf.symm rfl)
      rwa [he]
    have hp : P v = 0 := (WithLp.equiv 2 (E × F)).injective (Prod.ext hf hs)
    have he := W.starProjection_inner_eq_zero v (pair (x, y)) hxy
    change ⟪v - P v, pair (x, y)⟫_ℂ = 0 at he
    rw [hp, sub_zero, WithLp.prod_inner_apply] at he
    change ⟪(0 : E), x⟫_ℂ + ⟪y, y⟫_ℂ = 0 at he
    exact hy (inner_self_eq_zero.mp (by simpa only [inner_zero_left, zero_add] using he))
  · intro g a
    let ρ := sumAction R S
    have hρ (g : G) (z : H) : ‖ρ g z‖ = ‖z‖ := by
      have hi : ⟪ρ g z, ρ g z⟫_ℂ = ⟪z, z⟫_ℂ := by
        simp only [WithLp.prod_inner_apply]
        change ⟪R g z.fst, R g z.fst⟫_ℂ + ⟪S g z.snd, S g z.snd⟫_ℂ = _
        rw [huR, huS]
        rfl
      have he := congrArg (fun c : ℂ => RCLike.re c) hi
      change RCLike.re ⟪ρ g z, ρ g z⟫_ℂ = RCLike.re ⟪z, z⟫_ℂ at he
      rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner] at he
      nlinarith [norm_nonneg (ρ g z), norm_nonneg z]
    have he := congrArg WithLp.snd
      (Langlands.Analysis.starProjection_map_of_invariant ρ hρ W hW g (j a))
    change (P (pair (R g a, S g 0))).snd = S g (T a) at he
    rw [map_zero] at he
    exact he

end Projection

include R S N μ hpq e f in
omit [IsTopologicalGroup G] [CompleteSpace E] [CompleteSpace F] [BorelSpace N]
  [SecondCountableTopology N] [μ.IsMulLeftInvariant] [SFinite μ] in
private def holderPairingGraph : Submodule ℂ H := by
  letI : ENNReal.HolderConjugate q p := hpq.symm
  let β' := holderCoefficientPairing S R N μ (p := q) (q := p) f e
  exact
    { carrier := {z | ∃ hz : z.fst ∈ A, ∀ b : B, β' b ⟨z.fst, hz⟩ = ⟪(b : F), z.snd⟫_ℂ}
      zero_mem' := by
        refine ⟨(A).zero_mem, fun b => ?_⟩
        change β' b 0 = ⟪(b : F), (0 : F)⟫_ℂ
        rw [map_zero, inner_zero_right]
      add_mem' {z w} := by
        rintro ⟨hz, hz'⟩ ⟨hw, hw'⟩
        refine ⟨(A).add_mem hz hw, fun b => ?_⟩
        change β' b (⟨z.fst, hz⟩ + ⟨w.fst, hw⟩) = ⟪(b : F), z.snd + w.snd⟫_ℂ
        rw [map_add, hz', hw', inner_add_right]
      smul_mem' c z := by
        rintro ⟨hz, hz'⟩
        refine ⟨(A).smul_mem c hz, fun b => ?_⟩
        change β' b (c • ⟨z.fst, hz⟩) = ⟪(b : F), c • z.snd⟫_ℂ
        rw [map_smul, hz', inner_smul_right, smul_eq_mul] }

include hpq in
omit [CompleteSpace E] [CompleteSpace F] [SecondCountableTopology N] [SFinite μ] in
private theorem holderPairingGraph_stable
    (huS : ∀ (g : N) x y, ⟪S g.val x, S g.val y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : N) (z : H) (hz : z ∈ holderPairingGraph R S N μ (p := p) (q := q) e f) :
    pair (R g.val z.fst, S g.val z.snd) ∈ holderPairingGraph R S N μ (p := p) (q := q) e f := by
  let _ : ENNReal.HolderConjugate q p := hpq.symm
  let β' := holderCoefficientPairing S R N μ (p := q) (q := p) f e
  obtain ⟨hz, hz'⟩ := hz
  refine ⟨inverseCoefficientDomain_translate R N μ p e g hz, fun b => ?_⟩
  let b₀ : B := ⟨S g.val⁻¹ b, inverseCoefficientDomain_translate S N μ q f g⁻¹ b.prop⟩
  have h := holderCoefficientPairing_translate S R N μ f e b₀ ⟨z.fst, hz⟩ g
  have hinv (v : F) : S g.val (S g.val⁻¹ v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hb : (⟨S g.val b₀, inverseCoefficientDomain_translate S N μ q f g b₀.prop⟩ : B) = b :=
    Subtype.ext (hinv b)
  rw [hb] at h
  calc
    _ = β' b₀ ⟨z.fst, hz⟩ := h
    _ = ⟪(b₀ : F), z.snd⟫_ℂ := hz' b₀
    _ = _ := by
      change ⟪S g.val⁻¹ (b : F), z.snd⟫_ℂ = ⟪(b : F), S g.val z.snd⟫_ℂ
      rw [← huS g (S g.val⁻¹ (b : F)) z.snd, hinv]

variable (K : Subgroup G) [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

include hpq ν in
/-- A nonzero pairing of coefficients of two compact-finite vectors yields an
equivalence of the irreducible unitary representations on `N`. -/
theorem equivalent_of_nonzero_holderCoefficientPairing
    (hKN : K ≤ N) (hR : IsContinuousRepresentation R) (hS : IsContinuousRepresentation S)
    (huR : ∀ (g : N) x y, ⟪R g.val x, R g.val y⟫_ℂ = ⟪x, y⟫_ℂ)
    (huS : ∀ (g : N) x y, ⟪S g.val x, S g.val y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirrR : IsTopologicallyIrreducible (R.comp N.subtype))
    (hirrS : IsTopologicallyIrreducible (S.comp N.subtype))
    (hadmR : IsAdmissible R K) (hadmS : IsAdmissible S K)
    (hA : ∀ a, IsFiniteVector (normCompactRepresentation K R) a → a ∈ A)
    (hB : ∀ b, IsFiniteVector (normCompactRepresentation K S) b → b ∈ B)
    (hdens : Dense {b : F | IsFiniteVector (normCompactRepresentation K S) b})
    (a : E) (ha : IsFiniteVector (normCompactRepresentation K R) a)
    (b : F) (hb : IsFiniteVector (normCompactRepresentation K S) b)
    (hn : β ⟨a, hA a ha⟩ ⟨b, hB b hb⟩ ≠ 0) :
    ∃ U : E ≃L[ℂ] F, ∀ (g : N) x, U (R g.val x) = S g.val (U x) := by
  let _ : ENNReal.HolderConjugate q p := hpq.symm
  let β' := holderCoefficientPairing S R N μ (p := q) (q := p) f e
  let W₀ := holderPairingGraph R S N μ (p := p) (q := q) e f
  let W := W₀.topologicalClosure
  let _ : CompleteSpace W := W₀.isClosed_topologicalClosure.completeSpace_coe
  have hW (g : N) (z : H) (hz : z ∈ W) : pair (R g.val z.fst, S g.val z.snd) ∈ W := by
    let U : H →L[ℂ] H := (pairEquiv).symm.toContinuousLinearMap.comp
      (((R g.val).prodMap (S g.val)).comp (pairEquiv).toContinuousLinearMap)
    have hmap : Set.MapsTo U (W₀ : Set H) (W₀ : Set H) :=
      fun z hz => holderPairingGraph_stable R S N μ e f huS g z hz
    exact hmap.closure U.continuous hz
  have hvert (y : F) (hy : pair ((0 : E), y) ∈ W) : y = 0 := by
    have hzero : Set.EqOn (fun b => ⟪b, y⟫_ℂ) (fun _ => 0)
        {b : F | IsFiniteVector (normCompactRepresentation K S) b} := by
      intro b hb
      obtain ⟨L, hL⟩ := exists_continuous_holderCoefficientPairing S R N μ f e K ν hKN hR
        hS (fun k => huS ⟨k.val, hKN k.prop⟩) hadmR hB hA b hb
      have he : Set.EqOn (fun z : H => L z.fst) (fun z : H => ⟪b, z.snd⟫_ℂ) (W₀ : Set H) := by
        intro z hz
        obtain ⟨hz, hz'⟩ := hz
        exact (hL ⟨z.fst, hz⟩).symm.trans (hz' ⟨b, hB b hb⟩)
      have hv := he.closure (L.continuous.comp (WithLp.continuous_fst 2 E F))
        (continuous_const.inner (WithLp.continuous_snd 2 E F)) hy
      change L 0 = ⟪b, y⟫_ℂ at hv
      simpa only [map_zero] using hv.symm
    exact inner_self_eq_zero.mp
      (hzero.closure (continuous_id.inner continuous_const) continuous_const (hdens y))
  obtain ⟨L, hL⟩ := exists_continuous_holderCoefficientPairing R S N μ e f K ν hKN hS
    hR (fun k => huR ⟨k.val, hKN k.prop⟩) hadmS hA hB a ha
  let y := (InnerProductSpace.toDual ℂ F).symm L
  have hy (z : F) : ⟪y, z⟫_ℂ = L z := InnerProductSpace.toDual_symm_apply
  have hy₀ : y ≠ 0 := by
    intro h
    apply hn
    rw [hL, ← hy, h, inner_zero_left]
  have hxy : pair (a, y) ∈ W₀ := by
    refine ⟨hA a ha, fun b => ?_⟩
    change β' b ⟨a, hA a ha⟩ = ⟪(b : F), y⟫_ℂ
    rw [holderCoefficientPairing_swap S R N μ f e, hL, ← hy, inner_conj_symm]
  obtain ⟨T, hT₀, hT⟩ := exists_intertwiner_of_projection (R.comp N.subtype)
    (S.comp N.subtype) huR huS W hW hvert a hy₀ (W₀.le_topologicalClosure hxy)
  exact exists_equivalence_of_nonzero_unitary_intertwiner (R.comp N.subtype) (S.comp N.subtype)
    huR huS hirrR hirrS T hT₀ hT

end Langlands.Archimedean
