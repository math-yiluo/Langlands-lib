import Langlands.Endoscopy.Generic.FiberClassRows
import Langlands.Endoscopy.Generic.FiberRowsProof
import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # Transporting orbital terms to a complete local norm row -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration Tempered BaseChange
  MulAction NormedSpace Filter
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h x a f b r

namespace FiberClassRows

private theorem transport {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {θ : G →* G} {y y' : G} {m : Measure (twistedCentralizer θ y)}
    {q : Measure (LeftQuotient (twistedCentralizer θ y))}
    (hn : IsCentralizerNormalized θ y μ m q) (hy : IsTwistedConjugate ⊤ θ y y') :
    ∃ (m' : Measure (twistedCentralizer θ y'))
      (q' : Measure (LeftQuotient (twistedCentralizer θ y'))),
      IsCentralizerNormalized θ y' μ m' q' ∧
      ∀ b : G → ℂ, twistedOrbitalIntegral θ y q b = twistedOrbitalIntegral θ y' q' b := by
  obtain ⟨x, _, hx⟩ := hy
  change twistedConj θ x y = y' at hx
  subst y'
  obtain ⟨hhaar, hri, hq⟩ := hn
  let E := twistedCentralizerConj θ y x
  have hri' := isMulRightInvariant_map E m
  exact ⟨m.map E, q.map (twistedOrbitQuotientConj θ y x),
    ⟨E.isHaarMeasure_map m, hri', isCompatible_map_twistedConj θ y x m _ μ rfl q hq⟩,
    fun b => (twistedOrbitalIntegral_map_conj θ y x q b).2.symm⟩

private theorem single {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {θ : G →* G} {y : G}
    {m : Measure (twistedCentralizer θ y)} {q : Measure (LeftQuotient (twistedCentralizer θ y))}
    (hn : IsCentralizerNormalized θ y μ m q) (w : ℂ) :
    ∃ T : TwistedTransferDatum.{g,0,0} G θ Unit, T.IsNormalized μ ∧
      ∃ idx : Fin 1 ≃ T.Rep (), (∀ n, T.rep () (idx n) = y) ∧
        T.factor () y = w ∧ T.quotientMeasure y = q := by
  classical
  let T : TwistedTransferDatum.{g,0,0} G θ Unit := {
    Rep := fun _ => Fin 1
    repFintype := fun _ => inferInstance
    rep := fun _ _ => y
    factor := fun _ _ => w
    centralizerMeasure := Function.update (fun _ => 0) y m
    quotientMeasure := Function.update (fun _ => 0) y q }
  refine ⟨T, ?_, Equiv.refl _, fun _ => rfl, rfl, by simp only [T, Function.update_self]⟩
  intro γ j
  simp only [T, Function.update_self]
  exact hn

private theorem enumerate {J : Type r} [Fintype J] (P : J → Prop) :
    ∃ (k : ℕ) (idx : Fin k ↪ J), ∀ j, j ∈ Set.range idx ↔ P j := by
  classical
  let e := (Fintype.equivFin (Subtype P)).symm
  refine ⟨_, e.toEmbedding.trans (Function.Embedding.subtype P), fun j => ⟨?_, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    exact (e n).property
  · intro h
    exact ⟨e.symm ⟨j,h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨j,h⟩)⟩

private theorem miss {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type h} [Group H] [TopologicalSpace H] [T2Space H] [MeasurableSpace H]
    {ν : Measure H} {θ : MulAut G} {ι : H →* G} {V : Set H} {δ : ℝ}
    {P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G}
    (hf : TwistedFibers ν θ ι V δ P) (u : SchwartzBruhat G)
    {X : Type x} [TopologicalSpace X] (e : OpenPartialHomeomorph X H)
    {U : Set X} (hU : U ⊆ e.source) (y : G)
    (q : Measure (LeftQuotient (twistedCentralizer θ.toMonoidHom y)))
    (hy : ¬∃ v ∈ U, IsTwistedConjugate ⊤ θ.toMonoidHom y (ι (e v)))
    (φ : SchwartzBruhat X) (hs : Function.support φ ⊆ U) :
    twistedOrbitalIntegral θ.toMonoidHom y q (tensorLift e P u φ) = 0 := by
  obtain ⟨b,hb⟩ := GermDilation.transport e φ (hs.trans hU)
  rw [tensorLift, chartTransport_eq hb]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  induction z using Quotient.inductionOn with
  | h x =>
    rw [twistedOrbitFunction_mk]
    by_contra hn
    obtain ⟨g, _, j, hj, _, hg⟩ := (hf u b).1 _ hn
    have ht := hb.2.1 hj
    have hv : e.symm j ∈ Function.support φ := by
      rw [Function.mem_support, ← hb.2.2 _ (e.map_target ht), e.right_inv ht]
      exact hj
    apply hy
    refine ⟨e.symm j, hs hv, ?_⟩
    rw [e.right_inv ht]
    refine ⟨x * g, Subgroup.mem_top _, ?_⟩
    change g * ι j * (θ g)⁻¹ = x⁻¹ * y * θ x at hg
    change (x * g)⁻¹ * y * θ (x * g) = ι j
    rw [map_mul, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc y, ← mul_assoc x⁻¹, ← mul_assoc x⁻¹,
      ← hg]
    group

end FiberClassRows

open FiberClassRows

set_option maxHeartbeats 1800000 in
theorem fiberClassRows : FiberClassRowsStatement.{g,h,x,a,f,b,r} := by
  intro G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ μ _ _ _ ν _ _ θ ι V δ P u
    F _ _ _ _ A _ _ _ _ X _ _ _ _ _ _ σ i ρ e hθ hi hfix hd hf hu hσ h1 hinv hmul
    hnear hr hii hic hi0 hsk ha he hv hexp
  obtain ⟨W, hw, hw0, hwe, rows⟩ := fiberRows.{g,h,x,a,f,0,0} (F := F) μ ν θ ι V δ P u σ i ρ e
    hθ hi hfix hd hf hu hσ h1 hinv hmul hnear hr hii hic hi0 hsk ha he hv hexp
  let ρ' := (Units.coeHom A).comp ρ
  have hr' : Function.Injective ρ' := fun _ _ h => hr (Units.ext h)
  have ha' (j : H) (v : X) : i (j • v) = ρ' j * i v * ρ' j⁻¹ := by
    change i (j • v) = (ρ j).val * i v * (ρ j⁻¹).val
    rw [map_inv, ha]
  obtain ⟨f, h0, _, _, htr, _, _⟩ := fiberChart (F := F) μ ν θ ι V δ P u i ρ' e
    hθ hi hfix hd hf hu hr' hii hic hi0 ha' he hv hexp
  let U := W ∩ f.source
  have hU : U ⊆ e.source := fun _ hx => hwe hx.1
  refine ⟨U, hw.inter f.open_source, ⟨hw0,h0⟩, hU, ?_⟩
  intro I T N hT hN γ c hsep
  let hit := fun j => ∃ v ∈ U, IsTwistedConjugate ⊤ θ.toMonoidHom (T.rep γ j) (ι (e v))
  obtain ⟨k, idx, hidx⟩ := FiberClassRows.enumerate hit
  have aux (n : Fin k) : ∃ t : OrbitTerm ν X, t.x ∈ U ∧
      IsTwistedConjugate ⊤ θ.toMonoidHom (T.rep γ (idx n)) (ι (e t.x)) ∧
      t.weight = c * T.factor γ (T.rep γ (idx n)) / (δ : ℂ) ∧
      ∀ φ : SchwartzBruhat X, Function.support φ ⊆ U →
        let y := T.rep γ (idx n)
        twistedOrbitalIntegral θ.toMonoidHom y (T.quotientMeasure y) (tensorLift e P u φ) =
          (δ : ℂ)⁻¹ * t.integral φ := by
    obtain ⟨v, hvU, hy⟩ := (hidx _).mp ⟨n,rfl⟩
    have hp := hsep v hvU (((hN γ).1 _).mpr ⟨idx n,hy⟩)
    obtain ⟨_, q, hn, hval⟩ := FiberClassRows.transport (hT γ (idx n)) hy
    obtain ⟨S, hS, a, rep, fac, hq⟩ := FiberClassRows.single hn (T.factor γ (T.rep γ (idx n)))
    obtain ⟨t, ht, _⟩ := rows S hS () c 1 a.toEmbedding (fun _ => v)
      (fun j => ⟨hvU.1, hp, rep j⟩)
      (fun j hj => (hj ⟨a.symm j,a.apply_symm_apply j⟩).elim)
    obtain ⟨htx, hwgt, hI⟩ := ht 0
    change (t 0).weight = c * S.factor () (S.rep () (a 0)) / (δ : ℂ) at hwgt
    rw [rep, fac] at hwgt
    refine ⟨t 0, htx.symm ▸ hvU, ?_, hwgt, fun φ hs => ?_⟩
    · rw [htx]
      exact hy
    · have heq := hI φ (fun x hx => (hs hx).1)
      change twistedOrbitalIntegral θ.toMonoidHom (S.rep () (a 0)) (S.quotientMeasure (S.rep () (a 0)))
        (tensorLift e P u φ) = _ at heq
      rw [rep, hq] at heq
      exact (hval _).trans heq
  choose term hterm using aux
  refine ⟨⟨k,term⟩, idx, hidx, ?_, hterm, ?_⟩
  · intro v hvU
    have ho (n : Fin k) : v ∈ orbit H (term n).x ↔
        IsTwistedConjugate ⊤ θ.toMonoidHom (T.rep γ (idx n)) (ι (e v)) := by
      obtain ⟨hx, hy, _⟩ := hterm n
      constructor
      · rintro ⟨j,hj⟩
        apply hy.trans
        refine ⟨ι j⁻¹, Subgroup.mem_top _, (htr _ hx.2 v hvU.2 _).mpr ⟨j⁻¹,rfl,?_⟩⟩
        rw [inv_inv]
        exact hj
      · intro h
        obtain ⟨y, _, heq⟩ := hy.symm.trans h
        obtain ⟨j, _, hj⟩ := (htr _ hx.2 v hvU.2 y).mp heq
        exact ⟨j⁻¹, hj⟩
    rw [(hN γ).1]
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨n,rfl⟩ := (hidx j).mpr ⟨v,hvU,hj⟩
      refine ⟨n, (ho n).mpr hj, fun m hm => idx.injective ?_⟩
      exact (hN γ).2 _ _ (((ho m).mp hm).trans hj.symm)
    · rintro ⟨n, hn, _⟩
      exact ⟨idx n, (ho n).mp hn⟩
  · intro φ hs
    rw [OrbitRow.value, LinearMap.sum_apply, Finset.mul_sum]
    refine Fintype.sum_of_injective idx idx.injective _ _ (fun j hj => ?_) (fun n => ?_)
    · rw [FiberClassRows.miss hf u e hU _ _ (mt (hidx j).mpr hj) φ hs, mul_zero, mul_zero]
    · obtain ⟨_, _, hwgt, hI⟩ := hterm n
      simp only [LinearMap.smul_apply, smul_eq_mul, hwgt, hI φ hs, div_eq_mul_inv, mul_assoc]

end Langlands.Endoscopy.Generic
