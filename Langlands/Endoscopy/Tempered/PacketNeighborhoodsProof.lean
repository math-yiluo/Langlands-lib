import Langlands.Endoscopy.Tempered.PacketNeighborhoodsStatement
import Langlands.Endoscopy.Tempered.ChartClassesProof
import Langlands.Endoscopy.Tempered.ChartTransferProof
import Langlands.Endoscopy.Tempered.PacketChartProof
import Langlands.Endoscopy.Generic.TensorChartsProof
import Langlands.Endoscopy.Generic.TensorSlicesProof

/-! # The group comparison and orbital rays from the same dilation law -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Generic MeasureTheory HarmonicAnalysis
open TraceFormula QuotientIntegration BaseChange MulAction ActionOrbital Filter
open HarmonicAnalysis.UnitConjugation TablePlace ChartRows

universe u v w i g r o a h j k l n p

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type} [TopologicalSpace Y] [MulAction G Y]

private def onQuotient (f : G → ℂ)
    (m : Σ S : Subgroup G, Σ a : MeasurableSpace (LeftQuotient S), @Measure _ a) : ℂ :=
  letI := m.2.1
  ∫ q, f q.out ∂m.2.2

private theorem term_apply (T : OrbitTerm μ Y) (f : SchwartzBruhat Y) :
    T.integral f = onQuotient (fun u => f (u⁻¹ • T.x)) T.quotientMeasure := by
  let := T.space
  change (∫ q, orbitFunction G T.x f q ∂T.ν) = ∫ q, f (q.out⁻¹ • T.x) ∂T.ν
  exact integral_congr_ae (Eventually.of_forall fun q =>
    congrArg (orbitFunction G T.x f) q.out_eq.symm)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup Y] [Module F Y] [SMulCommClass G F Y]
    {A B : OrbitRow μ Y} {d : ℕ}

/-- Rescaling the row is dual to precomposing the test with square dilation. -/
theorem OrbitRow.Rescales.value [IsModuleTopology F Y] {t : Fˣ}
    (h : A.Rescales B d t) (f : SchwartzBruhat Y) :
    B.value f = dilationRadius t ^ d * A.value (scalarDilation ((t ^ 2)⁻¹) f) := by
  obtain ⟨σ, hσ⟩ := h
  simp only [OrbitRow.value, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv σ
  intro i
  obtain ⟨hx, hm, hw⟩ := hσ i
  rw [hw, mul_assoc, term_apply, term_apply, hm, hx]
  have hc (u : G) : u⁻¹ • (t ^ 2 • (A.term i).x) = t ^ 2 • (u⁻¹ • (A.term i).x) :=
    smul_comm _ _ _
  simp only [scalarDilation_apply, inv_inv, hc]

/-- A row at the power `s^m` gives exactly the required orbital ray. -/
theorem OrbitRow.Rescales.ray [IsModuleTopology F Y] {s : Fˣ} {m : ℕ}
    (h : A.Rescales B d (s ^ m)) : A.ray d s m = B.value := by
  have hp : dilationRadius (s ^ m) ^ d = (dilationRadius s ^ d) ^ m := by
    rw [dilationRadius, dilationRadius, map_pow, NNReal.coe_pow, Complex.ofReal_pow,
      ← pow_mul, ← pow_mul, mul_comm m d]
  apply LinearMap.ext
  intro f
  rw [h.value, hp, ← pow_mul s, mul_comm m 2, pow_mul s]
  rfl

variable {I : Type i} {T : TwistedTransferDatum.{g,i,j} G (MonoidHom.id G) I}
    {e : OpenPartialHomeomorph Y G} {γ : I}

/-- Rescale the Lie row inversely to the parameter in the group chart.
Both the point and its weight then recover the original group class. -/
theorem OrbitRow.Rescales.corresponds {t : Fˣ} (h : A.Rescales B d t⁻¹)
    (ha : Corresponds T e d γ (1 : Fˣ) A) : Corresponds T e d γ t B := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := ha
  have ht : dilationRadius t * dilationRadius t⁻¹ = 1 := by
    simp only [dilationRadius, ← Complex.ofReal_mul, ← NNReal.coe_mul, ← map_mul,
      mul_inv_cancel, map_one, NNReal.coe_one, Complex.ofReal_one]
  refine ⟨σ.symm.trans τ, ?_⟩
  intro j
  obtain ⟨i, rfl⟩ := σ.surjective j
  obtain ⟨hx, hm, hw⟩ := hσ i
  obtain ⟨hw', w, hm', u, hu, he⟩ := hτ i
  simp only [one_pow, one_smul] at hu he
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  refine ⟨?_, w, hm.trans hm', u, ?_⟩
  · rw [hw, ← mul_assoc, ← mul_pow, ht]
    simpa only [dilationRadius, map_one, NNReal.coe_one, Complex.ofReal_one] using hw'
  · rw [hx, smul_comm u⁻¹, ← mul_smul, ← mul_pow, mul_inv_cancel, one_pow, one_smul]
    exact ⟨hu, he⟩

/-- Match the classes of an undilated fiber using normalized centralizers. -/
theorem ChartRows.Fiber.corresponds [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [μ.IsHaarMeasure] (h : Fiber T e γ A)
    (he : ConjugacyChart e) (hT : T.IsNormalized μ) (d : ℕ) :
    Corresponds T e d γ (1 : Fˣ) A := by
  obtain ⟨ha, ht, sep, hit, hit', V, w, rep, act, cover, weight⟩ := h
  refine chartClasses T e d γ (1 : Fˣ) A he hT ha ht ?_ sep ?_ hit' ?_ ?_
  · intro i j g hg
    exact rep.separates i j ⟨g⁻¹, hg⟩
  · simpa only [one_pow, one_smul] using hit
  · intro x hx
    rw [← cover x hx]
    simp only [one_pow, one_smul]
    constructor
    · rintro ⟨i, u, rfl⟩
      exact (act i u).1
    · intro hv
      obtain ⟨i, u, hu⟩ := rep.covers x hv
      exact ⟨i, u⁻¹, by rw [inv_inv]; exact hu⟩
  · intro i j u v hx hv
    simp only [one_pow, one_smul] at hx hv
    simpa only [dilationRadius, map_one, NNReal.coe_one, Complex.ofReal_one, one_pow, one_mul]
      using (weight _ hx j v hv.symm).trans (act i u).2

end

set_option maxHeartbeats 2500000 in
/-- Use the same family of Lie fibers for the group neighborhoods and for
the three simultaneous orbital rays. -/
theorem packetNeighborhoods : PacketNeighborhoodsStatement.{u,v,w,i,g,r,o,a,h,j,k,l,n,p} := by
  intro P _ _ O H K _ _ _ _ _ _ _ _ ν _ _ _ _ _ _ _ _ _ _ ρ _ _ c b T L R
    full hT hL hR nT nL nR F _ _ _ _ Y Z W _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q X A B e e₁ e₂ d r₁ r₂
    act he he₁ he₂ ho₁ ho₂ scale C _ ξ v v' U hv hv' hv₀ hU src tgt fibers
  obtain ⟨_, hl, hr, eqn⟩ := packetChart P O c b T L R full hT hL hR
  let : LocallyCompactSpace P.H := (P.B.group P.x).identity.isOpen.locallyCompactSpace
  constructor
  · have prod := tensorSlices.{h,h,0,0,0,0,0,0} ν ρ act
    choose M hM using fun q => (prod (A q) (B q)).1
    refine ⟨M, hM, tensorCharts (F := F) X A B M e e₁ e₂ d r₁ r₂ _
      ho₁ ho₂ act hM (fun q => ((prod (A q) (B q)).2 _ (hM q)).1) ?_⟩
    rw [show P.chartMatches (factorChart P.positiveGroup P.negativeGroup c b) = _ from
      funext fun f => funext fun g => propext (eqn f g)]
    refine chartTransfer (F := F) T L R hl hr X A B e e₁ e₂ d r₁ r₂ he he₁ he₂
      ξ v v' U hv hv' hv₀ hU src tgt ?_
    intro γ hγ t
    obtain ⟨q, hx, ha, hb⟩ := fibers γ hγ
    obtain ⟨q', sx, sa, sb⟩ := scale q t⁻¹
    exact ⟨q', sx.corresponds (hx.corresponds he nT d),
      sa.corresponds (ha.corresponds he₁ nL r₁), sb.corresponds (hb.corresponds he₂ nR r₂)⟩
  · intro q₀ s m
    obtain ⟨q, sx, sa, sb⟩ := scale q₀ (s ^ m)
    exact ⟨q, sx.ray, sa.ray, sb.ray⟩

end Langlands.Endoscopy.Tempered
