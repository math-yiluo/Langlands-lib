import Langlands.Stabilization.Local.Weighted.StableCentralStatement
import Langlands.Stabilization.Local.Weighted.StableLocalizationProof
import Langlands.Stabilization.Local.Weighted.EquisingularComparisonProof
import Langlands.Stabilization.Local.Weighted.Expansions.RigidityProof

/-! # Vanishing on the stable kernel by the central expansion -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.LogGerm Expansions
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private Expansions.dense_near from Langlands.Stabilization.Local.Weighted.Expansions.RigidityProof

namespace StableCentral

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- A constant whose germ is that of a function equivalent to a generically
vanishing one is zero. -/
private theorem constant_zero {I : Type} [Fintype I] {S : Finset (I → ℤ)} (hS : 0 ∉ S)
    {d : Torus F I → ℝ} (hd : IsRadius d)
    (hb : ∃ b : ℝ, 0 < b ∧ ∀ᶠ a in 𝓝 1, d a ≤ b * coordinateRadius a)
    {u g : Torus F I → ℂ} (hu : GenericEq S u 0) (he : Equivalent S d u g)
    (x : ℂ) (hg : germ F I g = germ F I (fun _ => x)) : x = 0 := by
  have hz : Equivalent S d g 0 := by
    obtain ⟨r, hr, hs⟩ := he.symm
    refine ⟨r, hr, fun c hc => ?_⟩
    obtain ⟨C, hC, h⟩ := hs c hc
    refine ⟨C, hC, ?_⟩
    filter_upwards [h, hu] with a ha ha' hdom
    have hzero := ha' (by
      intro α hα hwall
      have hpos := lt_of_le_of_lt (mul_nonneg hc.le (hd.1 a)) (hdom α hα)
      simp [hwall] at hpos)
    rw [Pi.sub_apply, ← hzero]
    exact ha hdom
  have hlog : (fun _ : Torus F I => x) ∈ logSpan F S := by
    have h1 : (1 : Torus F I → ℂ) ∈ logSpan F S := Submodule.subset_span (mem_insert _ _)
    simpa [Pi.smul_def] using (logSpan F S).smul_mem x h1
  have h0 := germUniqueness F I S hS d hd hb g ⟨_, hlog, hg.symm⟩ hz
  have hconst : (fun _ : Torus F I => x) =ᶠ[atOne F I] (fun _ => 0) :=
    Germ.coe_eq.mp (hg.symm.trans h0)
  by_contra hx
  exact (Expansions.dense_near hconst).self_of_nhds (Eventually.of_forall fun _ => hx)

/-- A coefficient lifted to the stable quotient evaluates to zero against a
functional vanishing on the stable quotient. -/
private theorem lifted_zero {A : Tests.{0,0}} {p : Filter A.Index} {s : A.Index → A.Index →₀ ℂ}
    {I : Type} [Fintype I] {N : ℕ} {W : Type} [Group W] [TopologicalSpace W]
    (R : StableRow.{0,0,0,0,0,0} p s F N I W)
    (w : Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p R.r))
    (hw : ∀ x, w (stableInclusion p s R.r x) = 0) (J : Submodule ℤ (I → ℤ))
    (v : stableFibre p s) (h : R.sigma J v ∈ LinearMap.range
      (stableCoefficient p s R.r (rationalU F N R.S R.n J))) : R.evaluate J w (R.sigma J v) = 0 := by
  obtain ⟨q, hq⟩ := h
  rw [← hq]
  clear hq
  induction q using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul b x =>
    change w (stableInclusion p s R.r x) • b.val = 0
    rw [hw, zero_smul]

variable {X M : SourceSpace F} {t : LocalTriplet X} {L : SourceLevi X M}
  {S : StableInputs t L} {D : StableClassParameter M} {c : D.T} {laws : DescentLaws.{0}}
  {P : StabilityDomain} {B : LocalSystemB X}

/-- The ambient term vanishes on the stable kernel under the stable lifts. -/
private theorem top_zero (hk : S.ConstantStable laws) (A : StableCentralChart S D c laws)
    (v : D.inputs S.levi c) (hl : A.Lifts v) (f : X.tests.Q)
    (hf : f ∈ stableKernel X.tests (sourceRows X S.ambient)) : A.top v f = 0 := by
  refine Finset.sum_eq_zero fun J hJ => lifted_zero A.row (A.test f) ?_ J v (hl J hJ)
  intro x
  obtain ⟨y, rfl⟩ := (stableAnn (D.atClass c) (sourceRows M S.levi) A.row.r).mkQ_surjective x
  exact (A.pairing f (forgetStable _ _ y)).trans ((Submodule.mem_dualAnnihilator _).mp
    y.property.2 _ (hk f hf))

/-- Support over the fibre of `c` gives an input for the class filter at `c`. -/
private theorem input {δ : Dist M.tests} (hδ : δ ∈ stableSourceOver M S.levi (D.fibre c)) :
    δ ∈ D.inputs S.levi c := by
  have he := supported_eq_onSet id (sourceTests M.d D.P) D.P.value (fun _ => rfl) {c}
  have hp : D.P.value ⁻¹' {c} = overSemisimple M.α (D.fibre c) :=
    D.jordan.preimage (fun s hs => by simp [StableClassParameter.fibre, hs])
  rw [hp, (sourceTests M.d D.P).supported_eq_sum (finite_singleton c), iSup_singleton] at he
  exact ⟨he.symm ▸ hδ.1.2, hδ.2⟩

/-- Off the walls the translated integral vanishes on the stable kernel. -/
private theorem translated_zero (hex : S.Equisingular B) (hreg : S.RegularStability B)
    (A : StableCentralChart S D c laws) (v : D.inputs S.levi c)
    (hv : v.val ∈ stableSourceOver M S.levi (D.fibre c)) (f : X.tests.Q)
    (hf : f ∈ stableKernel X.tests (sourceRows X S.ambient)) :
    GenericEq A.walls (fun a => S.integral B (A.translated v a) f) 0 := by
  filter_upwards [A.generic] with a ha hwall
  have he := ((equisingularComparisonLaws L).2.2 t).2 S B hex hreg _ (ha hwall)
  have ht := ((stableLocalizationLaws M S.levi).2 _ (A.measures a)).2 _ _ hv
  have hs := (((sourceStabilityLaws M X).2.2 _ _).2 _).mp he _ ht
  exact (Submodule.mem_dualAnnihilator _).mp hs f hf

/-- The intermediate terms vanish on the stable kernel by induction. -/
private theorem middle_zero (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    {I : Type} (m : StableMiddle P S I) (f : X.tests.Q)
    (hf : f ∈ stableKernel X.tests (sourceRows X S.ambient)) (a : Torus F I) :
    m.rows.integral B (m.coefficient a).val f = 0 := by
  have hs := ih.2 m.levi.upper m.larger m.rows m.selected B
  have ht := (((sourceStabilityLaws m.levi.Y X).2.2 _ _).2 _).mp hs _ (m.coefficient a).property
  rw [m.ambient] at ht
  exact (Submodule.mem_dualAnnihilator _).mp ht f hf

/-- Stability over the semisimple fibre of one parameter value. -/
private theorem one_fibre (hk : S.ConstantStable laws)
    (ih : LocalInductionHypotheses (StabilityAssertion P) t L)
    (hex : S.Equisingular B) (hreg : S.RegularStability B) (hdev : S.Developments P D laws B)
    (c : D.T) : stableSourceOver M S.levi (D.fibre c) ≤
      (stableDual X.tests (sourceRows X S.ambient)).comap (S.integral B) := by
  intro δ hδ
  by_cases hz : δ = 0
  · rw [hz]
    exact Submodule.zero_mem _
  let v : D.inputs S.levi c := ⟨δ, input (S := S) hδ⟩
  obtain ⟨A⟩ := hdev c v hδ hz
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  obtain ⟨g, he, hg⟩ := A.expansion f
  have hm (i : A.H) : (fun a => (A.middle i).rows.integral B ((A.middle i).coefficient a).val f) =
      (0 : Torus F A.chart.I → ℂ) := funext (middle_zero ih (A.middle i) f hf)
  simp only [top_zero hk A.chart v A.lifts f hf, hm, map_zero, Finset.sum_const_zero, add_zero] at hg
  exact constant_zero A.chart.nonzero A.chart.radius A.chart.bound
    (translated_zero hex hreg A.chart v hδ f hf) he _ hg

end StableCentral

open StableCentral in
/-- MW III.7.6(ii): vanishing of the ambient term and stability of the stable
weighted integrals. -/
theorem stableCentralLaws : StableCentralLaws := by
  intro F _ _ _ _ _ X M t L S D laws hk
  refine ⟨fun _ A => top_zero hk A, ?_⟩
  intro P ih hex hreg hdev B
  apply (((sourceStabilityLaws M X).2.2 _ _).2 _).mpr
  have hle : stableSourceGeom M S.levi ≤
      (stableDual X.tests (sourceRows X S.ambient)).comap (S.integral B) := by
    rw [((stableLocalizationLaws M S.levi).1 D).2]
    exact iSup_le (one_fibre hk ih (hex B) (hreg B) (hdev B))
  exact fun _ hδ => hle hδ

end Langlands.Stabilization.Local.Weighted
