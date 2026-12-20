import Langlands.Endoscopy.Weighted.PinnedJordan
import Langlands.Endoscopy.Weighted.TwistedJordanProof
import Langlands.Endoscopy.Weighted.ChartTopologyProof
import Langlands.Endoscopy.Weighted.TwistedPowerProof
import Langlands.Endoscopy.Weighted.JordanSupportProof

/-! # Rational Jordan decomposition via the semidirect product -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology ValuativeRel
open scoped CategoryTheory.MonObj SemidirectProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField
  Langlands.AlgebraicGeometry.PointTopology

universe u v w

private theorem coordinate_mem {A X : Type*} [Group A] (B : TwistedSpace A X)
    (o δ ξ : X) (g : A) (h : δ = B.left g ξ)
    (K : Subgroup A) (hg : g ∈ K) (hd : (B.chart o).symm δ ∈ K) :
    (B.chart o).symm ξ ∈ K := by
  have he : (B.chart o).symm δ = g * (B.chart o).symm ξ := by
    apply (B.chart o).injective
    rw [Equiv.apply_symm_apply]
    change δ = B.left _ o
    rw [B.mul_left, show B.left ((B.chart o).symm ξ) o = ξ from (B.chart o).apply_symm_apply _]
    exact h
  rw [he] at hd
  simpa using K.mul_mem (K.inv_mem hg) hd

private theorem unit_coordinate {A X : Type*} [Group A] [TopologicalSpace A]
    (B : TwistedSpace A X) (U : TwistedUnit B) (δ : X) (hd : U.test B δ ≠ 0) :
    (B.chart U.origin).symm δ ∈ U.K := by
  classical
  have hm : ∃ a ∈ U.K, B.left a U.origin = δ := by
    simpa [TwistedUnit.test, Set.indicator] using hd
  obtain ⟨g, hg, rfl⟩ := hm
  change (B.chart U.origin).symm (B.chart U.origin g) ∈ U.K
  simpa using hg

/-- Apply rational power descent and the topological decomposition in the chart. -/
theorem pinnedJordanOfTwistedJordan (hJ : TwistedJordanStatement.{u, v, max u w}) :
    PinnedJordanStatement.{u, v, w} := by
  intro F E _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine (baseChanged F E G).X.left := isAffine_of_isAffineHom (baseChanged F E G).X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : TopologicalSpace (rationalPoints (baseChanged F E G)) :=
    rationalPointTopology E (baseChanged F E G).X
  intro C _ _ _ φ hφ X B o t θ a b h
  let p := residueChar F
  let H := rationalPoints (baseChanged F E G) ⋊[φ] C
  let i := chartInclusion E G φ
  let j := twistedChart E G φ B o t θ
  obtain ⟨ht, h₂, hi, hV, hcompact⟩ := chartTopology F E G φ hφ
  let : IsTopologicalGroup (rationalPoints G) := (localFieldLinearTopology F G).1
  let : IsTopologicalGroup H := ht
  let : T2Space H := h₂
  obtain ⟨hl, hr, hp, hpow⟩ := twistedPower F E G φ B o t θ p a b h
  have r : TwistedRealization B i j := ⟨hi, hl, hr⟩
  have hprime : p.Prime := residueChar_prime F
  obtain ⟨hex, hf⟩ := hJ p hprime B i j r
  have hm := Nat.mul_pos h.component.1 h.exponent.1
  have hc := h.component.2.1.mul_right h.exponent.2
  have key (δ : X) (K : Subgroup (rationalPoints G)) (hK : HasChartSubgroup E G (φ θ) t K)
      (hd : (B.chart o).symm δ ∈ K) : j δ ^ (a * b) ∈ K.map i := by
    obtain ⟨J, htJ, hsJ, rfl⟩ := hK
    exact hpow δ J htJ hsJ hd
  refine ⟨fun δ hd => hex hV δ hd (hp δ), ?_, ?_⟩
  · intro δ ξ g hd
    obtain ⟨hu, hg, hz, hk⟩ := hf δ ξ g hd
    refine ⟨hu, hg, hz, ?_, fun U => (jordanSupport p hprime.pos B U i j r δ ξ g hd).2⟩
    intro K hK hclosed hδ
    have hgK := (hk K hclosed).mpr ⟨a * b, hm, hc, key δ K hK hδ⟩
    exact ⟨hgK, coordinate_mem B o δ ξ g hd.factor K hgK hδ⟩
  · intro U ho hK δ hδ
    have hd := unit_coordinate B U δ hδ
    rw [ho] at hd
    have hy := key δ U.K hK hd
    refine ⟨hcompact (j δ) U.K U.isCompact (a * b) hm hy, ?_⟩
    intro ξ g hj
    exact (jordanSupport p hprime.pos B U i j r δ ξ g hj).1 hδ ⟨a * b, hm, hc, hy⟩

/-- Twisted Jordan decomposition in the pinned chart. -/
theorem pinnedJordan : PinnedJordanStatement.{u, v, w} :=
  pinnedJordanOfTwistedJordan twistedJordan

end Langlands.Endoscopy.Weighted
