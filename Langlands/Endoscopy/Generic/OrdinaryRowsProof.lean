import Langlands.Endoscopy.Generic.OrdinaryRows
import Langlands.Endoscopy.Tempered.OrbitMatchingProof
import Langlands.Endoscopy.Weighted.CoverIntegrability
import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # Ordinary orbital sums by transport to a common centralizer quotient -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange MulAction

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe h f x b r

namespace OrdinaryRows
variable {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}

private theorem move [ν.IsHaarMeasure] {y z : H}
    {m : Measure (twistedCentralizer (MonoidHom.id H) y)}
    {q : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) y))}
    (hn : IsCentralizerNormalized (MonoidHom.id H) y ν m q)
    (hy : IsTwistedConjugate ⊤ (MonoidHom.id H) y z) :
    ∃ (m' : Measure (twistedCentralizer (MonoidHom.id H) z))
      (q' : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) z))),
      IsCentralizerNormalized (MonoidHom.id H) z ν m' q' ∧
      ∀ f : H → ℂ, orbitalIntegral z q' f = orbitalIntegral y q f := by
  obtain ⟨j,_,rfl⟩ := hy
  obtain ⟨hm,hr,hq⟩ := hn
  let E := twistedCentralizerConj (MonoidHom.id H) y j
  have hri := isMulRightInvariant_map E m
  refine ⟨m.map E, q.map (twistedOrbitQuotientConj (MonoidHom.id H) y j),
    ⟨E.isHaarMeasure_map m,hri,?_⟩,fun f => ?_⟩
  · exact isCompatible_map_twistedConj (MonoidHom.id H) y j m _ ν rfl q hq
  · exact (twistedOrbitalIntegral_map_conj (MonoidHom.id H) y j q f).2

omit [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] in
private theorem vanish {e : Set H} {y : H}
    (q : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) y)))
    (hm : ∀ z ∈ e, ¬ IsTwistedConjugate ⊤ (MonoidHom.id H) y z)
    (f : SchwartzBruhat H) (hs : Function.support f ⊆ e) : orbitalIntegral y q f = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with a
  induction a using Quotient.inductionOn with
  | h j => exact not_ne_iff.mp fun h => hm _ (hs h) ⟨j,Subgroup.mem_top _,rfl⟩

variable [SigmaCompactSpace H] {X : Type x} [TopologicalSpace X] [MulAction H X]
  [ContinuousSMul H X]

private theorem realize [T2Space X] [LocallyCompactSpace X] (x : X) (hc : IsClosed (orbit H x))
    (y : H) (hcent : ∀ j : H, j ∈ stabilizer H x ↔ j⁻¹ * y * j = y) (w w' : ℂ)
    (C : Subgroup H) (he : C = stabilizer H x)
    (m : Measure C) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (q : Measure (LeftQuotient C)) (hq : IsCompatible C ν m q)
    (u : SchwartzBruhat H → LeftQuotient C → ℂ)
    (hu : ∀ f (j : H), u f (Quotient.mk _ j) = f (j⁻¹ * y * j)) :
    ∃ (A : OrbitTerm ν X) (c : A.GroupClass), A.x = x ∧ A.weight = w ∧ c.γ = y ∧
      c.weight = w' ∧ ∀ f, c.integral f = ∫ a, u f a ∂q := by
  subst C
  have := hq.regular
  have hc' := Weighted.RationalLie.closedOrbitEmbedding H x hc
  have hi (φ : SchwartzBruhat X) : Integrable (ActionOrbital.orbitFunction H x φ) q := by
    have he : ActionOrbital.orbitFunction H x φ =
        (φ : X → ℂ) ∘ ActionOrbital.orbitFunction H x id := by
      funext z
      induction z using Quotient.inductionOn with
      | h j => rfl
    rw [he]
    exact (φ.continuous.comp hc'.continuous).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_isClosedEmbedding hc')
  let A : OrbitTerm ν X := ⟨x,w,_,inferInstance,q,
    ⟨_,inferInstance,inferInstance,m,inferInstance,inferInstance,hq⟩,hi⟩
  let c : A.GroupClass := ⟨y,w',hcent⟩
  refine ⟨A,c,rfl,rfl,rfl,rfl,fun f => ?_⟩
  have he : c.functionOnQuotient f = u f := by
    funext z
    induction z using Quotient.inductionOn with
    | h j => exact (hu f j).symm
  change (∫ a, c.functionOnQuotient f a ∂q) = _
  rw [he]

variable {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [AddCommGroup X] [Module F X] [FiniteDimensional F X] [IsModuleTopology F X] [SMulCommClass H F X]

private theorem one [ν.IsHaarMeasure] {e : OpenPartialHomeomorph X H} (he : ConjugacyChart e)
    (t : Fˣ) (d : ℕ) (y : H) (w : ℂ) {m : Measure (twistedCentralizer (MonoidHom.id H) y)}
    {q : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) y))}
    (hn : IsCentralizerNormalized (MonoidHom.id H) y ν m q)
    (x : X) (hs : t ^ 2 • x ∈ e.source) (hc : IsClosed (orbit H (t ^ 2 • x)))
    (hy : IsTwistedConjugate ⊤ (MonoidHom.id H) y (e (t ^ 2 • x))) :
    ∃ (A : OrbitTerm ν X) (c : A.GroupClass),
      t ^ 2 • A.x ∈ e.source ∧ c.γ = e (t ^ 2 • A.x) ∧ c.InChartAt e d t ∧ c.weight = w ∧
      (∀ v, t ^ 2 • v ∈ e.source → (v ∈ orbit H A.x ↔
        IsTwistedConjugate ⊤ (MonoidHom.id H) y (e (t ^ 2 • v)))) ∧
      ∀ f : SchwartzBruhat H, c.integral f = orbitalIntegral y q f := by
  have := t2Space_of_finiteDimensional F X
  have := locallyCompactSpace_of_finiteDimensional F X
  have hsm (j : H) : j • (t ^ 2 • x) = t ^ 2 • (j • x) := smul_comm j ((t ^ 2 : Fˣ) : F) x
  have hco : IsClosed (orbit H x) := by
    have heq : orbit H x = (fun v : X => t ^ 2 • v) ⁻¹' orbit H (t ^ 2 • x) := by
      ext v
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨j,hsm j⟩
      · rintro ⟨j,hj⟩
        exact ⟨j,MulAction.injective (t ^ 2) ((hsm j).symm.trans hj)⟩
    rw [heq]
    exact hc.preimage (continuous_const.smul continuous_id' : Continuous (fun v : X =>
      ((t ^ 2 : Fˣ) : F) • v))
  let z := e (t ^ 2 • x)
  have ht (v : X) (hv : t ^ 2 • v ∈ e.source) (j : H) :
      j⁻¹ * z * j = e (t ^ 2 • v) ↔ j⁻¹ • x = v := by
    rw [show z = e (t ^ 2 • x) from rfl, he _ hs _ hv j, hsm, (MulAction.injective (t ^ 2)).eq_iff]
  have hcent (j : H) : j ∈ stabilizer H x ↔ j⁻¹ * z * j = z := by
    change j • x = x ↔ j⁻¹ * z * j = e (t ^ 2 • x)
    rw [ht x hs, inv_smul_eq_iff, eq_comm]
  have heq : twistedCentralizer (MonoidHom.id H) z = stabilizer H x := by
    ext j
    exact (hcent j).symm
  obtain ⟨m',q',⟨hm,hr,hq⟩,hf⟩ := move hn hy
  obtain ⟨A,c,hx,hw,hz,hw',hint⟩ := realize x hco z hcent (w / dilationRadius t ^ d) w _ heq
    m' q' hq (fun f => twistedOrbitFunction (MonoidHom.id H) z f) (fun _ _ => rfl)
  refine ⟨A,c,hx.symm ▸ hs,by rw [hx,hz],⟨?_,?_⟩,hw',?_,?_⟩
  · have h : dilationRadius t ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr distribHaarChar_pos.ne')
    rw [hw,hw',mul_div_cancel₀ _ (pow_ne_zero d h)]
  · intro j
    dsimp only
    rw [hx,hz]
    have hg (hj : t ^ 2 • (j⁻¹ • x) ∈ e.source) : e (t ^ 2 • (j⁻¹ • x)) = j⁻¹ * z * j :=
      ((ht _ hj j).mpr rfl).symm
    refine ⟨⟨fun hj => hg hj ▸ e.map_source hj,fun hj => ?_⟩,hg⟩
    have h := (he _ hs _ (e.map_target hj) j).mp (e.right_inv hj).symm
    rw [hsm] at h
    exact h.symm ▸ e.map_target hj
  · rw [hx]
    intro v hv
    constructor
    · rintro ⟨j,hj⟩
      refine hy.trans ⟨j⁻¹,Subgroup.mem_top _,(ht _ hv j⁻¹).mpr ?_⟩
      rw [inv_inv]
      exact hj
    · intro h
      obtain ⟨j,_,hj⟩ := hy.symm.trans h
      exact ⟨j⁻¹,(ht _ hv j).mp hj⟩
  · intro f
    exact (hint f).trans (hf f)

end OrdinaryRows

set_option maxHeartbeats 700000 in
theorem ordinaryRows : OrdinaryRowsStatement.{h,f,x,b,r} := by
  classical
  intro H _ _ _ _ _ _ _ _ ν _ F _ _ _ _ X _ _ _ _ _ _ _ _ e d I T he hT hclosed
  have aux (t : Fˣ) (γ : I) : ∃ A : OrbitRow ν X,
      ∃ (idx : Fin A.count ↪ T.Rep γ) (c : A.Classes),
        (∀ j, j ∈ Set.range idx ↔ ∃ v ∈ e.source,
          IsTwistedConjugate ⊤ (MonoidHom.id H) (T.rep γ j) (e v)) ∧
        (∀ k, let y := T.rep γ (idx k)
          let v := t ^ 2 • (A.term k).x
          v ∈ e.source ∧ (c k).γ = e v ∧ (c k).InChartAt e d t ∧
          (c k).weight = T.factor γ y ∧
          (∀ x, t ^ 2 • x ∈ e.source → (x ∈ orbit H (A.term k).x ↔
            IsTwistedConjugate ⊤ (MonoidHom.id H) y (e (t ^ 2 • x)))) ∧
          ∀ f : SchwartzBruhat H, (c k).integral f = orbitalIntegral y (T.quotientMeasure y) f) ∧
        ∀ f : SchwartzBruhat H, Function.support f ⊆ e.target →
          ordinarySum T γ f = A.groupValue c f := by
    let hit (j : T.Rep γ) := ∃ v ∈ e.source,
      IsTwistedConjugate ⊤ (MonoidHom.id H) (T.rep γ j) (e v)
    let E := (Fintype.equivFin (Subtype hit)).symm
    let idx := E.toEmbedding.trans (Function.Embedding.subtype hit)
    have hidx (j) : j ∈ Set.range idx ↔ hit j := by
      constructor
      · rintro ⟨k,rfl⟩
        exact (E k).property
      · intro hj
        exact ⟨E.symm ⟨j,hj⟩,congrArg Subtype.val (E.apply_symm_apply ⟨j,hj⟩)⟩
    have hpt (k) : ∃ x : X, t ^ 2 • x ∈ e.source ∧ IsClosed (orbit H (t ^ 2 • x)) ∧
        IsTwistedConjugate ⊤ (MonoidHom.id H) (T.rep γ (idx k)) (e (t ^ 2 • x)) := by
      obtain ⟨v,hv,hy⟩ := (hidx _).mp ⟨k,rfl⟩
      refine ⟨(t ^ 2)⁻¹ • v,?_⟩
      rw [smul_inv_smul]
      exact ⟨hv,hclosed γ _ v hv hy,hy⟩
    choose x hx using hpt
    choose A c hc using fun k => OrdinaryRows.one he t d _ (T.factor γ (T.rep γ (idx k)))
      (hT γ (idx k)) (x k) (hx k).1 (hx k).2.1 (hx k).2.2
    refine ⟨⟨_,A⟩,idx,c,hidx,hc,fun f hf => ?_⟩
    rw [ordinarySum,OrbitRow.groupValue]
    symm
    refine Fintype.sum_of_injective idx idx.injective _ _ (fun j hj => ?_) (fun k => ?_)
    · have hm (z : H) (hz : z ∈ e.target) : ¬ IsTwistedConjugate ⊤ (MonoidHom.id H)
          (T.rep γ j) z := by
        intro hy
        exact hj ((hidx j).mpr ⟨e.symm z,e.map_target hz,by rw [e.right_inv hz]; exact hy⟩)
      rw [OrdinaryRows.vanish _ hm f hf,mul_zero]
    · obtain ⟨_,_,_,hw,_,hI⟩ := hc k
      rw [hw,hI]
  choose R hR using aux
  refine ⟨R,hR,?_⟩
  intro rank hr t φ f hf γ
  obtain ⟨_,c,_,hc,hs⟩ := hR t γ
  rw [hs f hf.2.1]
  exact (R t γ).groupValue_eq c hr (fun k => (hc k).2.2.1) hf

end Langlands.Endoscopy.Generic
