import Langlands.Ngo.Counting.LocalMass
import Langlands.Ngo.Counting.IntegralModelProof
import Langlands.Ngo.Counting.ModelTransportProof
import Langlands.Ngo.Counting.TwistPartitionProof
import Langlands.Ngo.Counting.RationalComparisonProof
import Langlands.Ngo.Counting.OrbitalMassProof

/-! # Weighted mass of the twisted groupoid for the integral test -/

namespace Langlands.Ngo.Counting

open CategoryTheory MeasureTheory MulAction TwistedCoset
open GroupoidCardinality Endoscopy.ActionOrbital QuotientIntegration
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w t r i l

private theorem changeMeasure {G : Type w} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (J : Subgroup G)
    [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
    {dg : Measure G} {ν : Measure (LeftQuotient J)} {μ μ' : Measure J}
    [μ.IsMulRightInvariant] [μ'.IsMulRightInvariant] (h : μ = μ')
    (hc : IsCompatible J dg μ ν) : IsCompatible J dg μ' ν := by
  subst μ'
  exact hc

set_option maxHeartbeats 1200000 in
/-- Sum the masses obtained from integral points with the prescribed normalization. -/
theorem localMass : LocalMassStatement.{u,v,w,t,r,i,l} := by
  intro Γ _ _ B _ _ X _ _ _ x _ h A G _ σ Y _ θ hθ F Q _ _ _ _ _ _ _ _ _ E f hE y
    horbit hcomm K L U V hL hLang hV hK htest P _ s φ hφ hσ hker M _ τ he _ D hD hact
    T N dg _ dt _ _ ι hKo hKc hvol hNo hNc hA hconj
  obtain ⟨g, j, hg, hj, hcover⟩ := rationalComparison Γ B X x A.repr A.class_repr G σ Y θ
    hθ E.toMulEquiv f hE horbit
  have hpart (z : TwistedGroupoid s τ he) : ∃! c, twistClass s τ he (φ (j c)) z :=
    (twistPartition G σ L hL hLang Y y hcomm P s φ hφ hσ hker M τ he
      (fun m => (D m).val) hD hact z).2 _ g j hj hcover
  have hmodel (c : RationalClasses B x) :
      letI := A.measurableSpace c
      IsOrbitalModel s τ (φ (j c)) ((A.repr c).val • x.val) K U dg
        (dt.real (N : Set T)) (A.measure c) := by
    let b := A.repr c
    let z : fixedPoints Γ X := ⟨b.val • x.val, b.property⟩
    let H := stabilizer F z.val
    let J := stabilizer Q (g c • y)
    have hz : g c • y = (f z).val := hg c
    have hH (a : F) : E a ∈ J ↔ a ∈ H := by
      change E a • (g c • y) = g c • y ↔ a • z.val = z.val
      rw [hz]
      exact (hE a z z).symm
    have hU (a : F) : (E a)⁻¹ • (g c • y) ∈ V ↔ a⁻¹ • z.val ∈ U := by
      have hfixed : a⁻¹ • z.val ∈ fixedPoints Γ X := by
        intro γ
        change γ • ((a⁻¹ : F).val • z.val) = (a⁻¹ : F).val • z.val
        rw [smul_distrib_smul, (a⁻¹ : F).property γ, z.property γ]
      let p : fixedPoints Γ X := ⟨_, hfixed⟩
      rw [hz, ← map_inv, (hE a⁻¹ z p).mp rfl]
      exact htest p
    obtain ⟨q, hq, hm⟩ := modelTransport F X z.val K U Q Y (g c • y) (integral σ L)
      V E hH hK hU
    let := A.measurableSpace c
    obtain ⟨hclosed, hb, d, hd, hdg⟩ := hA c
    let : MeasurableSpace (LeftQuotient J) := borel _
    let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
    apply (hm dg (A.measure c) (dt.real (N : Set T)) P M s τ (φ (j c))).mpr
    let k := subgroupContinuousMulEquiv E H J hH
    have hk (a : H) : (k a).val = E a.val := rfl
    have hJ : IsClosed (J : Set Q) := by
      have hpre : (J : Set Q) = E.symm ⁻¹' (H : Set F) := by
        ext a
        have := hH (E.symm a)
        rw [E.apply_symm_apply] at this
        exact this
      rw [hpre]
      exact hclosed.preimage E.symm.continuous
    refine integralModel G σ L hL hLang Y y V hV P s φ hφ hσ hker M τ he D hD hact
      (j c) (fun a => congrArg Subtype.val (hcomm (j c) a).eq) (g c) (hj c)
      (Measure.map E dg) dt hNo hNc hJ (Measure.map q (A.measure c)) (d.trans k) ?_ ?_
    · intro a
      exact hconj b (g c) hz a (d a).val (hd a)
    · let := isMulRightInvariant_map d dt
      let := isMulRightInvariant_map k (Measure.map d dt)
      let := isMulRightInvariant_map (d.trans k) dt
      have hm₁ : Measurable (⇑k) := k.continuous.measurable
      have hm₂ : Measurable (⇑d) := d.continuous.measurable
      have hmap : Measure.map k (Measure.map d dt) = Measure.map (d.trans k) dt := by
        rw [Measure.map_map hm₁ hm₂]
        rfl
      exact changeMeasure J hmap
        (isCompatible_map_equiv E H J k hk q hq dg (Measure.map d dt) (A.measure c) hdg)
  obtain ⟨hf, hsum⟩ := orbitalMass P M s τ he Γ B X x h A (fun c => φ (j c)) hpart
    dg K hKo hKc hvol U (dt.real (N : Set T)) hmodel
  refine ⟨hf, ?_⟩
  intro χ hχ weight hw
  exact hsum χ hχ weight (fun c => hw (A.repr c) (g c) (hg c) (j c) (hj c))

end Langlands.Ngo.Counting
