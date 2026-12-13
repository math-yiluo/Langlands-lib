import Langlands.Covering.KazhdanPatterson.KPWindowCharacterBound
import Langlands.Covering.KazhdanPatterson.KPChamberCharacterBound
import Langlands.Covering.KazhdanPatterson.PowerSlopeReduction

/-! # The uniform discriminant bound on the determinant window -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory GeneralLinear
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 2400000 in
theorem kpWindowCharacterBound : KPWindowCharacterBoundStatement := by
  classical
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr
  obtain _ | m := r
  · exact (Nat.not_lt_zero _ hr).elim
  intro c hc ψ hψ G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F (m + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m + 1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro Q
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace G.Extension := borel G.Extension
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro μZ _ V _ _ ρ hρ hir hgen Θ _ hΘ hcompact
  have := LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
  have := D.nonarchimedeanGroup
  let π : KPGenuineSmoothRep.{0, 0} G D.topology ε := ⟨SmoothRep.of ρ hρ.1.1, hgen⟩
  obtain ⟨ϖ, hϖ⟩ := Iwasawa.exists_isUniformizingElement F
  obtain ⟨K, hK, hrep⟩ := Jacquet.exists_power_slope_reduction ϖ n hϖ (NeZero.pos n) m
  choose C hC hbound using fun B : BlockShape (m + 1) =>
    kpChamberCharacterBound G D hn B ε (K B) (hK B) μZ π hρ hir Θ hΘ hcompact
  let : Fintype (BlockShape (m + 1)) := Fintype.ofFinite _
  refine ⟨∑ B, C B, Finset.sum_nonneg (fun B _ => hC B), ?_⟩
  intro g _ hg
  obtain ⟨L, _, _, _, _, φ, hφ, hv, B, P, y, a, s, d, hy, ha, hch, he⟩ := hrep _ hg
  obtain ⟨p, hp⟩ := projection_surjective G P
  let b : PositiveBlockScalars F B := ⟨a, ha⟩
  let z := (kpPositiveBlockLift G B b).val
  let u := p⁻¹ * g * p
  have hu : projection G u = projection G z.val * B.leviEmbedding F y := by
    rw [show projection G z.val = _ from projection_kpPositiveBlockLift G B b]
    dsimp only [u]
    rw [map_mul, map_mul, map_inv, hp, he, map_mul]
    rfl
  have hx : projection G (z.val⁻¹ * u) = B.leviEmbedding F y := by
    rw [map_mul, map_inv, hu, inv_mul_cancel_left]
  let x : leviPreimage B G := ⟨z.val⁻¹ * u, ⟨y, hx.symm⟩⟩
  have hux : (kpPositiveTranslate G B x b).val = u := mul_inv_cancel_left z.val u
  have hval : Θ u = Θ g := (hΘ _ (by
    dsimp only [u]
    rw [map_mul, map_mul, map_inv, isRegularSemisimple_conj_iff]
    exact hg)).unique ((hΘ _ hg).conjugate p)
  have hw : kpWeylDiscriminantFactor (projection G u) = kpWeylDiscriminantFactor (projection G g) := by
    dsimp only [u, kpWeylDiscriminantFactor]
    have hconj := weylDiscriminant_conj (projection G p)⁻¹ (projection G g)
    rw [inv_inv] at hconj
    rw [map_mul, map_mul, map_inv, hconj]
  have h := hbound B L φ hφ hv x y s d hx (hx.symm ▸ hy) hch b
  dsimp only at h
  rw [hux, hval, hw] at h
  exact h.trans (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ B))

end Langlands.KazhdanPatterson
