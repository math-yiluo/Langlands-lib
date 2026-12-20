import Langlands.Endoscopy.CoTempered.RawIntegral
import Langlands.HarmonicAnalysis.SmoothWeakIntegralCompactSymmetry
import Langlands.Representation.Induction.CompactQuotientProof
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected

/-! # A convergent Weyl integral on the maximal induced submodule -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.MainDiagram

open GenericIntertwining MeasureTheory Aubert.General HarmonicAnalysis.SmoothWeakIntegral

universe g v v₀

/-- A parametrization preserving the measure pulls back every smooth scalar test. -/
private theorem pullback_weak {X Y H V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Group H] [TopologicalSpace H] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ H V} {μ : Measure X} {ν : Measure Y} {q : X → Y}
    (hq : MeasurePreserving q μ ν) {F : Y → V} {v : V} (h : HasIntegral ρ ν F v)
    (x : X → V) (hx : ∀ t, F (q t) = x t) : HasIntegral ρ μ x v := by
  rw [show x = fun t => F (q t) from (funext hx).symm]
  intro ℓ
  refine ⟨hq.integrable_comp_of_integrable (h ℓ).1, ?_⟩
  have hm := (h ℓ).1.aestronglyMeasurable
  rw [← hq.map_eq] at hm
  rw [← integral_map hq.measurable.aemeasurable hm, hq.map_eq]
  exact (h ℓ).2

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
  {P M N : Subgroup G} {D : OuterParabolic P M N}

/-- Conjugation by the image of a compact group in the Levi preserves radical Haar measure. -/
private theorem compact_conj_preserves (D : OuterParabolic P M N)
    [mN : MeasurableSpace N] [BorelSpace N] (μ : Measure N) [μ.IsHaarMeasure]
    {C : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (ι : C →* M) (hι : Continuous ι) (c : C) :
    MeasurePreserving (HaarModulus.normalizerConj N
      (Subgroup.inclusion D.split.levi_le_normalizer (ι c))) μ μ := by
  have hm : mN = borel N := BorelSpace.measurable_eq
  subst mN
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : LocallyCompactSpace N := D.closedRadical.locallyCompactSpace
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set G)
  let a := Subgroup.inclusion D.split.levi_le_normalizer (ι c)
  have hc : ι c ∈ (HaarModulus.halfCharacter N M D.split.levi_le_normalizer).ker :=
    closedHalfCharacter_eq_one_of_compact N M D.closedRadical D.split.levi_le_normalizer ι hι c
  rw [HaarModulus.halfCharacter_ker] at hc
  have ha : HaarModulus.normalizerCharacter N a = 1 := hc
  refine ⟨(HaarModulus.normalizerConj N a).continuous.measurable, ?_⟩
  have h := HaarModulus.normalizerCharacter_smul_map N a μ
  rwa [ha, Units.val_one, one_smul] at h

set_option maxHeartbeats 800000 in
/-- For the maximal Weyl integral, an algebraic linear functional suffices as soon as its
scalar integrand is integrable. -/
private theorem outer_linear (R : Reflection D) [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [μ.IsHaarMeasure] (π : SmoothRep.{0,g,v} ℂ M)
    (f : (Reflection.outer D).sections π.representation) (z : G) (v : π)
    (h : HasIntegral π.representation μ (fun n : N => f.1.1 (R.w⁻¹ * n * z)) v)
    (Λ : π →ₗ[ℂ] ℂ) (hΛ : MeasureTheory.Integrable (fun n : N => Λ (f.1.1 (R.w⁻¹ * n * z))) μ) :
    (∫ n : N, Λ (f.1.1 (R.w⁻¹ * n * z)) ∂μ) = Λ v := by
  let : LocallyCompactSpace N := D.closedRadical.locallyCompactSpace
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set G)
  let x : N → π := fun n => f.1.1 (R.w⁻¹ * n * z)
  let τ := inducingRepresentation D.split D.closedRadical π
  have hx : IsLocallyConstant x :=
    (Induction.eval_isLocallyConstant P τ f).comp_continuous
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  -- Pull the right stabilizer back along k ↦ z⁻¹ w k w⁻¹ z.
  let α : M ≃ₜ* M := R.onOuter.levi
  let ι : M →* G := (MulAut.conj z⁻¹).toMonoidHom.comp (M.subtype.comp α.toMonoidHom)
  have hι : Continuous ι :=
    (continuous_const.mul (continuous_subtype_val.comp α.continuous)).mul continuous_const
  obtain ⟨Kv, hKv⟩ := π.property v
  obtain ⟨Kf, hKf⟩ := Induction.smoothInduced_smooth P τ f
  obtain ⟨K, hK, hle⟩ := Plancherel.StandardIntertwining.compactCofinal D.closedLevi
    (Kv ⊓ Kf.comap ι hι)
  let : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.mp hK
  have hv : v ∈ fixedVectors π.representation K.toSubgroup :=
    fun k => hKv ⟨k, (hle k.property).1⟩
  -- The target Levi acts on the radical by conjugation.
  let a := (Subgroup.inclusion D.split.levi_le_normalizer).comp α.toMonoidHom
  let act : M → N → N := fun k => HaarModulus.normalizerConj N (a k)
  have hcont : Continuous (fun q : M × N => act q.1 q.2) := by
    have hb : Continuous (fun q : M × N => (α q.1 : G)) :=
      continuous_subtype_val.comp (α.continuous.comp continuous_fst)
    exact ((hb.mul (continuous_subtype_val.comp continuous_snd)).mul hb.inv).subtype_mk _
  have hone (n : N) : act 1 n = n := by
    change HaarModulus.normalizerConj N (a 1) n = n
    rw [map_one, HaarModulus.normalizerConj_one]
    rfl
  have hmul (k l : M) (n : N) : act (k * l) n = act k (act l n) := by
    change HaarModulus.normalizerConj N (a (k * l)) n = _
    rw [map_mul, HaarModulus.normalizerConj_mul]
    rfl
  have hpres (k : M) (hk : k ∈ K) : MeasurePreserving (act k) μ μ :=
    compact_conj_preserves D μ (α.toMonoidHom.comp K.toSubgroup.subtype)
      (α.continuous.comp continuous_subtype_val) ⟨k, hk⟩
  have hcov (k : M) (hk : k ∈ K) (n : N) : π.representation k (x n) = x (act k n) := by
    have hδ : HaarModulus.closedHalfCharacter N D.closedRadical P D.split.le_normalizer
        ⟨k, D.split.levi_le k.property⟩ = 1 :=
      Refinement.half_of_compact (D := D) k K.toSubgroup hk
    have he := normalizedInductionFunctor_covariant D.split D.closedRadical π f
      ⟨k, D.split.levi_le k.property⟩ (R.w⁻¹ * n * z)
    rw [hδ, Units.val_one, one_smul, D.split.projection_levi] at he
    have heq : (k : G) * (R.w⁻¹ * n * z) = R.w⁻¹ * (act k n : G) * z * ι k := by
      change _ = R.w⁻¹ * ((α k : G) * n * (α k : G)⁻¹) * z *
        (z⁻¹ * (α k : G) * (z⁻¹)⁻¹)
      rw [show (α k : G) = R.w * (k : G) * R.w⁻¹ from rfl]
      group
    change f.1.1 ((k : G) * (R.w⁻¹ * n * z)) = π.representation k (x n) at he
    rw [← he, heq]
    exact Induction.eval_mul_of_mem_fixedVectors P τ Kf.toSubgroup hKf ⟨ι k, (hle hk).2⟩ _
  obtain ⟨C, hCm, hCc, hCo, hCs, hCU⟩ :=
    exists_stable_compactOpen_exhaustion K.toSubgroup hK act hcont hone hmul
  exact HasIntegral.linear_eq_integral π.property K hK h hv hx act hpres hcov
    C hCm hCc hCo hCs hCU Λ hΛ

set_option maxHeartbeats 800000 in
/-- The two unnormalized Weyl operators commute with the inclusions on their common
convergence domain. -/
theorem rawIntegral : RawIntegralStatement.{g,v,v₀} := by
  intro G _ _ _ _ _ _ P M N D R hM₀ _ _ _ _ _ _ μ _ ν ν₀ e hq he hμ π σ i J J₀ hJ hJ₀ f
  apply Subtype.ext
  apply Subtype.ext
  funext z
  obtain ⟨F, hF, hv⟩ := hJ f z
  obtain ⟨F₀, hF₀, hv₀⟩ := hJ₀ (i.left f) z
  let x : N → π := fun n => f.1.1 (R.w⁻¹ * n * z)
  let T : π →ₗ[ℂ] σ :=
    { toFun := fun b => (i.j b).1.1 1
      map_add' := by
        intro b c
        rw [map_add]
        rfl
      map_smul' := by
        intro r b
        rw [map_smul]
        rfl }
  have hx := pullback_weak hq hv x hF
  have hx₀ := pullback_weak (hμ.comp hq) hv₀ (fun n => T (x n)) (by
    intro n
    let n₀ : R.fine.N := ⟨n, NestedParabolic.unipotent_le R.fine.radical n.property⟩
    have hn : R.Same n n₀ := by
      change (n : G) * (n : G)⁻¹ ∈ M ⊓ R.fine.N
      rw [mul_inv_cancel]
      exact Subgroup.one_mem _
    change F₀ (e (Quotient.mk _ n)) = _
    rw [he n n₀ hn, hF₀]
    exact i.left_eval f (R.w⁻¹ * n * z))
  rw [i.right_eval]
  refine hx₀.unique (Plancherel.StandardIntertwining.compactCofinal hM₀) σ.property ?_
  intro ℓ
  exact ⟨(hx₀ ℓ).1, outer_linear R μ π f z _ hx (ℓ.val.comp T) (hx₀ ℓ).1⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
