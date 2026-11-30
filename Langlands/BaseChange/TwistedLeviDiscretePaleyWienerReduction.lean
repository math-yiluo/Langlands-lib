import Langlands.BaseChange.PaleyWienerAssembly
import Langlands.BaseChange.TwistedLeviDiscreteSupportFixedLevelReduction
import Langlands.BaseChange.TwistedLeviDiscreteSupportPreservationProof
import Langlands.BaseChange.TwistedLeviFiniteOrbitCornerProof
import Langlands.BaseChange.TwistedLeviInductionTransferProof
import Langlands.BaseChange.TwistedLeviJacquetDescentAssembly
import Langlands.BaseChange.TwistedLeviJacquetMackeyStatement
import Langlands.BaseChange.TwistedPaleyWienerReduction
import Langlands.Representation.Smooth.FixedVectors.OrderProof
import Langlands.Representation.Parabolic.LeviInflationAdmissibilityProof

/-!
# Discrete trace Paley–Wiener on Levi products from Jacquet realization and Mackey relations

For a cyclic extension `E/F` of a characteristic-zero nonarchimedean local field with the
entrywise automorphism `σ`, `TwistedLeviDiscretePaleyWienerReductionStatement` is the
implication from relative twisted Jacquet trace realization on Levi products
(`TwistedLeviJacquetTraceRealizationStatement`, Rogawski (1988), Proposition 7.1) and the Mackey
relations of the descent operators (`TwistedLeviJacquetMackeyStatement`, Rogawski (1988),
Lemma 8.2 and §9) to the discrete case of the twisted trace Paley–Wiener theorem on Levi products
(`TwistedLeviDiscretePaleyWienerStatement`, Rogawski (1988), Propositions 9.1, 10.1 and 11.2).
The theorem `twistedLeviDiscretePaleyWienerReduction` proves the implication; it does not prove
either hypothesis. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear HarmonicAnalysis MeasureTheory

universe u v z

/-- Relative twisted Jacquet trace realization and the Mackey relations imply the discrete case
of the twisted trace Paley–Wiener theorem on Levi products. With field universe `u'`, extension
universe `v'` and carrier universe `z'`:

* `TwistedLeviJacquetTraceRealizationStatement` gives, for a refinement `C` of a block shape `B`,
  lifts of tests on the Levi product `M_C` to tests on `M_B` realizing the twisted traces of
  relative unnormalized Jacquet modules on admissible finite-length σ-pairs;
* `TwistedLeviJacquetMackeyStatement` says that for induction transfers `CT C` and Jacquet
  transfers `L C` over the proper refinements `C` of `B`, the operators
  `x ↦ x ∘ (L C ∘ CT C)` preserve the proper twisted induction span, act on the piece induced
  from `D` by a scalar `a C D` modulo pieces with more blocks, have `a C C ≠ 0`, and span a
  space closed under composition;
* the conclusion `TwistedLeviDiscretePaleyWienerStatement` says that a compactly dominated
  functional on the twisted distributions of `M_B`, regular on σ-induced families, that vanishes
  on the proper twisted induction span is a twisted trace functional.

This follows Rogawski (1988), Proposition 9.1 and the discrete step in the proof of
Proposition 11.2, which use Proposition 7.1, Lemma 8.2 and the finiteness of Proposition 10.1;
here the finiteness is supplied by `twistedLeviDiscreteSupportFixedLevel`. -/
def TwistedLeviDiscretePaleyWienerReductionStatement.{u', v', z'} : Prop :=
  TwistedLeviJacquetTraceRealizationStatement.{u', v', z'} →
    TwistedLeviJacquetMackeyStatement.{u', v', z'} →
      TwistedLeviDiscretePaleyWienerStatement.{u', v', z'}

private theorem leviAut_iterate_cyclic {F : Type u} [Field F] {E : Type v} [Field E]
    [Algebra F E] (σ : E ≃ₐ[F] E) {l n : ℕ} (hE : IsCyclicAlgebra σ l)
    (B : BlockShape n) (g : B.Levi E) : (⇑(leviAut σ B))^[l] g = g := by
  have h (k : ℕ) (i : Fin B.length) :
      ((⇑(leviAut σ B))^[k] g) i = (⇑(entrywiseAut σ (B.size i)))^[k] (g i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', leviAut_apply, ih]
  funext i
  rw [h, entrywiseAut_iterate_eq_pow, hE.pow_eq_one, entrywiseAut_one_apply]

private theorem relInduction_isAdmissible
    {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsNonarchimedeanLocalField E] {n : ℕ} {B C : BlockShape n}
    (hCB : C.parabolic E ≤ B.parabolic E)
    {V : Type z} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (C.Levi E) V)
    (hπ : IsAdmissible π) :
    IsAdmissible (Induction.smoothInduced (relParabolic E B C) (π.comp (relProjection E B C))) := by
  let := compactSpace_relParabolic_quotient (E := E) B C
  apply Induction.smoothInduced_isAdmissible_of_compactSpace
  exact (isAdmissible_comp_iff_of_open_surjective π (relProjection E B C)
    (continuous_relProjection B C) (isOpenMap_relProjection hCB)
    (fun m => ⟨relLeviSection hCB m, relProjection_section hCB m⟩)).mpr hπ

private theorem twistedDistribution_eq_zero_of_fixedVectors_eq_bot
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (f : Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup)
    {V : Type z} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (hπ : IsAdmissible π) (A : Module.End ℂ V) (hfix : fixedVectors π K.toSubgroup = ⊥) :
    twistedDistribution μ π hπ A f = 0 := by
  have hact : Hecke.integratedAction μ π hπ.1 f = 0 := by
    apply LinearMap.range_eq_bot.mp
    rw [← le_bot_iff, ← hfix]
    exact Hecke.integratedAction_range_le_fixedVectors μ π hπ.1 f.property
  rw [twistedDistribution_apply]
  refine (congrArg FiniteRankEnd.trace (Subtype.ext ?_)).trans (map_zero _)
  change (Hecke.integratedAction μ π hπ.1 f).comp A = 0
  rw [hact, LinearMap.zero_comp]

section MeasureCongr

variable {F : Type u} [CommRing F] [TopologicalSpace F]
  {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E] {n : ℕ} (σ : E ≃ₐ[F] E) (B : BlockShape n)
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] [T2Space (B.Levi E)]
  [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  {μ μ' : Measure (B.Levi E)} [μ.IsHaarMeasure] [μ'.IsHaarMeasure]

private theorem leviProperInducedSpan_congr_measure (h : μ = μ') :
    leviProperInducedSpan.{u,v,z} σ B μ = leviProperInducedSpan.{u,v,z} σ B μ' := by
  subst h
  rfl

end MeasureCongr

set_option maxHeartbeats 600000 in
/-- Assemble the discrete case from the relative Jacquet trace and Mackey identities. -/
theorem twistedLeviDiscretePaleyWiener_of_jacquet_prerequisites
    (jacquet : TwistedLeviJacquetTraceRealizationStatement.{u,v,z})
    (combinatorics : TwistedLeviJacquetMackeyStatement.{u,v,z}) :
    TwistedLeviDiscretePaleyWienerStatement.{u,v,z} := by
  classical
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE
  let := hE.1
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let : ∀ C : BlockShape n, MeasurableSpace (C.Levi E) := fun _ => borel _
  let : ∀ C : BlockShape n, BorelSpace (C.Levi E) := fun _ => ⟨rfl⟩
  let : ∀ C : BlockShape n, T2Space (C.Levi E) := levi_t2Space_of_finite F E
  let : ∀ C : BlockShape n, LocallyCompactSpace (C.Levi E) :=
    levi_locallyCompactSpace_of_finite F E
  let : ∀ C : BlockShape n, TotallyDisconnectedSpace (C.Levi E) :=
    levi_totallyDisconnectedSpace_of_finite F E
  intro B μ _ Φ hdom hreg hzero
  let μs : ∀ C : BlockShape n, Measure (C.Levi E) :=
    Function.update (fun C => (Measure.haar : Measure (C.Levi E))) B μ
  have hμ : μs B = μ := Function.update_self _ _ _
  let : ∀ C, (μs C).IsHaarMeasure := fun C => by
    rcases eq_or_ne C B with rfl | h
    · rw [hμ]
      infer_instance
    · simpa only [μs, Function.update_of_ne h] using
        (inferInstance : (Measure.haar : Measure (C.Levi E)).IsHaarMeasure)
  let tgt : ∀ D : BlockShape n, ProperRefinement E D → BlockShape n := fun _ C => C.1
  let Irr (C : BlockShape n) := twistedSpectrum.{z,v} (μs C) (leviAut σ C)
  let Disc (C : BlockShape n) := leviDiscreteSupportSpan.{u,v,z} σ C (μs C)
  let Good (C : BlockShape n) : Set (Module.Dual ℂ (Distribution (C.Levi E))) := { Ψ |
    IsCompactlyDominatedFunctional.{v,z} (leviAut σ C) (μs C) Ψ ∧
      IsLeviSigmaInducedRegularFunctional.{u,v,z} σ C (μs C) Ψ }
  choose CT hCT using fun (D : BlockShape n) (C : ProperRefinement E D) =>
    twistedLeviInductionTransfer.{u,v,z} F E σ l n hE D C.1 C.2.1 (μs D) (μs C.1)
  choose L c hL using fun D : BlockShape n =>
    twistedLeviJacquetDescentWithTransfer_of_prerequisites jacquet combinatorics F E σ l n hE
      μs D (CT D) (hCT D)
  have hind : PaleyWienerAssembly.inducedSpan tgt Irr CT B =
      leviProperInducedSpan.{u,v,z} σ B (μs B) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨C, θ, hθ, rfl⟩ := Set.mem_iUnion.mp hx
      obtain ⟨W, iAdd, iMod, π, hπ, A, hirr, rfl⟩ := hθ
      let := iAdd
      let := iMod
      have hI := relInduction_isAdmissible C.2.1 π hπ
      rw [Module.Dual.transpose_apply, hCT B C W π hπ A hI]
      exact twistedDistribution_mem_leviProperInducedSpan σ B (μs B)
        C.1 C.2.1 C.2.2 π hπ hirr A hI
    · apply Submodule.span_le.mpr
      rintro x ⟨C, hCB, hlen, X, iAdd, iMod, Ξ, hΞ, hirr, A, hI, rfl⟩
      let := iAdd
      let := iMod
      have he := hCT B ⟨C, hCB, hlen⟩ X Ξ hΞ A hI
      rw [← he]
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨⟨C, hCB, hlen⟩,
        Set.mem_image_of_mem _ (twistedDistribution_mem_twistedSpectrum _ _ hΞ hirr A)⟩)
  have hcover : ∀ θ ∈ Irr B, θ ∈ Disc B ⊔ PaleyWienerAssembly.inducedSpan tgt Irr CT B := by
    rintro θ ⟨W, iAdd, iMod, π, hπ, A, hirr, rfl⟩
    let := iAdd
    let := iMod
    rw [hind]
    by_cases h : twistedDistribution (μs B) π hπ A.toLinearMap ∈
        leviProperInducedSpan.{u,v,z} σ B (μs B)
    · exact Submodule.mem_sup_right h
    · exact Submodule.mem_sup_left
        (twistedDistribution_mem_twistedSpectrumSpan (μs B) (leviAut σ B) _ hπ hirr
          (Or.inl ⟨hπ, hirr, A, h⟩) A)
  have hspan : Disc B ≤ Submodule.span ℂ (Irr B) := by
    apply Submodule.span_mono
    rintro x ⟨W, iAdd, iMod, π, hπ, A, hirr, _, rfl⟩
    exact ⟨W, iAdd, iMod, π, hπ, A, hirr, rfl⟩
  have hagree : ∀ Ψ ∈ Good B, ∃ f : SchwartzBruhat (B.Levi E), ∀ d ∈ Disc B, Ψ d = d f := by
    rintro Ψ ⟨hΨd, hΨr⟩
    obtain ⟨J, _, hJ⟩ := hΨd
    obtain ⟨K, hKJ, hK, hσK⟩ := exists_compact_openSubgroup_symm_mem
      (leviAut σ B) (continuous_leviAut σ B) l hE.pos (leviAut_iterate_cyclic σ hE B) J
    obtain ⟨s, hs, hcov⟩ := twistedLeviDiscreteSupportFixedLevel.{u,v,z} F E σ l n hE B (μs B) K hK
    obtain ⟨f, hf⟩ := twistedLeviFiniteOrbitCorner.{u,v,z}
      F E σ l n hE B (μs B) K hK hσK s hs Ψ hΨr
    refine ⟨f.val, ?_⟩
    apply LinearMap.eqOn_span (f := Ψ) (g := Module.Dual.eval ℂ (SchwartzBruhat (B.Levi E)) f.val)
    rintro d ⟨W, iAdd, iMod, π, hπ, A, hirr, hdisc, rfl⟩
    let := iAdd
    let := iMod
    by_cases hfix : fixedVectors π K.toSubgroup = ⊥
    · have hJbot : fixedVectors π J.toSubgroup = ⊥ :=
        le_bot_iff.mp ((fixedVectors_antitone π hKJ).trans_eq hfix)
      exact (hJ W π hπ hirr hJbot A).trans
        (twistedDistribution_eq_zero_of_fixedVectors_eq_bot (μs B) K f π hπ A.toLinearMap hfix).symm
    · exact (hf W π hπ hirr A (hcov W π hπ hirr ⟨A⟩ hdisc hfix)).symm
  have hgood : Φ ∈ Good B :=
    ⟨(isCompactlyDominatedFunctional_congr_measure (leviAut σ B) Φ hμ).mpr hdom,
      (isLeviSigmaInducedRegularFunctional_congr_measure σ B Φ hμ).mpr hreg⟩
  have hann : ∀ x ∈ PaleyWienerAssembly.inducedSpan tgt Irr CT B, Φ x = 0 := by
    intro x hx
    rw [hind, leviProperInducedSpan_congr_measure σ B hμ] at hx
    exact hzero x hx
  have hre := PaleyWienerAssembly.exists_eq_eval_of_discrete
    (S := fun C : BlockShape n => SchwartzBruhat (C.Levi E)) tgt Irr Good CT L c Disc B hcover
    (fun C x hx => twistedLeviDiscreteSupportPreservation.{u,v,z}
      F E σ l n hE B C.1 C.2.1 (μs B) (μs C.1) (CT B C) (L B C)
      (hCT B C) ((hL B).1 C) x hx)
    (fun x hx => (hL B).2.2 x (hind ▸ hx)) hagree (hL B).2.1 hspan Φ hgood hann
  have htrace := (isTwistedTraceFunctional_iff (μs B) (leviAut σ B) Φ).mpr hre
  exact (isTwistedTraceFunctional_congr_measure (leviAut σ B) Φ hμ).mp htrace

/-- Proof of `TwistedLeviDiscretePaleyWienerReductionStatement`. The functional is interpolated
on the discrete span by a test `h` in a σ-stable compact open Hecke corner. For the induction
transfers `CT C` and Jacquet lifts `L C`, the operators `T_C x = x ∘ (L C ∘ CT C)` on
distributions preserve the discrete span. The Mackey relations give a finite linear combination
`∑ c C • T_C` equal to the identity on the proper twisted induction span. The functional is then
the twisted trace functional of `h - ∑ c C • L C (CT C h)`. -/
theorem twistedLeviDiscretePaleyWienerReduction.{u', v', z'} :
    TwistedLeviDiscretePaleyWienerReductionStatement.{u', v', z'} :=
  twistedLeviDiscretePaleyWiener_of_jacquet_prerequisites

end Langlands.BaseChange.TwistedLeviPaleyWiener
