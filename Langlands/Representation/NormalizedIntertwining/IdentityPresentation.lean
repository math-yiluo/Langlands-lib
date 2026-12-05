import Langlands.Representation.NormalizedIntertwining.UnnormalizedExistence
import Langlands.Group.GL.ParabolicQuotient

/-!
# The normalized presentation for the identity permutation

The identity permutation has no inversion coordinates. Its integral is evaluation
on the original induced function, and both normalizing products are empty.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel

universe uF uV

private theorem hasIntegral_eq_eval_of_le {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {P M U U' : Subgroup G} (h : Aubert.General.IsSemidirectDecomposition P M U)
    (hU : IsClosed (U : Set G)) (hM : IsClosed (M : Set G)) (hUU : U' ≤ U)
    (A : SmoothRep ℂ M) [MeasurableSpace (StandardIntertwining.QuotientSpace (U := U) U')]
    {μ : Measure (StandardIntertwining.QuotientSpace (U := U) U')} (hμ : μ Set.univ = 1)
    {f : (Aubert.General.DynamicNormalization.leviTwistedInductionFunctor h hU).obj A}
    {Jf : G → A} (hJf : StandardIntertwining.HasIntegral h hU U' A μ f Jf) (g : G) :
    Jf g = Induction.eval P (leviInflatedInducingRepresentation h hU A) f g := by
  have hconst : StandardIntertwining.integrand h hU U' A g f =
      fun _ => Induction.eval P (leviInflatedInducingRepresentation h hU A) f g := by
    funext q
    induction q using Quotient.inductionOn with
    | h u =>
      exact StandardIntertwining.source_unipotent_invariant h hU A f ⟨u, hUU u.property⟩ g
  have hJ := hJf g
  rw [hconst] at hJ
  apply hJ.unique (StandardIntertwining.compactCofinal hM) A.property
  let : IsFiniteMeasure μ := ⟨by simp [hμ]⟩
  intro ℓ
  exact ⟨integrable_const _, by simp [integral_const, Measure.real, hμ]⟩

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N}

theorem permutationInversions_one (m : ℕ) :
    permutationInversions m (1 : Equiv.Perm (Fin m)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro ij hij
  have h := (mem_permutationInversions_iff m 1 ij).1 hij
  exact (not_lt_of_ge h.1.le) h.2

private theorem weylRepresentative_one : weylRepresentative (F := F) B 1 = 1 := by
  have hblock : B.blockPermutation 1 = 1 := by
    apply Equiv.ext
    intro i
    obtain ⟨⟨j, x⟩, rfl⟩ := B.indexEquiv.surjective i
    exact B.blockPermutation_index 1 j x
  have hsign (i : Fin N) : titsExponent (1 : Equiv.Perm (Fin N)) i = 0 := by
    unfold titsExponent
    have h : (Finset.univ.filter fun k =>
        i < k ∧ (1 : Equiv.Perm (Fin N)) k < (1 : Equiv.Perm (Fin N)) i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro k hk
      have hk := (Finset.mem_filter.1 hk).2
      exact (not_lt_of_ge hk.1.le) hk.2
    rw [h, Finset.card_empty]
  have hdiag : titsSign F (1 : Equiv.Perm (Fin N)) = 1 := by
    apply Units.ext
    simp [titsSign, hsign]
  simp [weylRepresentative, hblock, titsLift, hdiag]

private theorem targetRadical_one : targetRadical F B 1 = B.unipotentSubgroup F.Carrier := by
  have h : (MulAut.conj (1 : GeneralLinear N F.Carrier)).toMonoidHom = MonoidHom.id _ := by
    ext g
    simp
  rw [targetRadical, weylRepresentative_one, inv_one, h, Subgroup.map_id]
  rfl

open MeasureTheory.Measure in
private theorem inversionMeasure_one_univ [MeasurableSpace F.Carrier] (μ : Measure F.Carrier) :
    letI := T.topology
    letI : MeasurableSpace (StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B 1)) := borel _
    inversionMeasure T B μ 1 Set.univ = 1 := by
  let := T.topology
  let : IsEmpty (InversionCoordinates B (1 : Equiv.Perm (Fin B.length))) :=
    ⟨fun x => (not_lt_of_ge x.1.1.2.le) x.1.2⟩
  let q := inversionQuotientPoint B 1 (fun _ => (0 : F.Carrier))
  have hconst : inversionQuotientPoint (F := F) B 1 = fun _ => q :=
    funext fun _ => congrArg (inversionQuotientPoint B 1) (Subsingleton.elim _ _)
  have hpi := pi_of_empty (fun _ : InversionCoordinates B 1 => μ) (fun _ => 0)
  simp [inversionMeasure, hconst, hpi]

/-- The intertwining integral for the identity permutation acts as the identity. -/
theorem intertwiningIntegral_one_apply [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}
    {A : InducedMap T B π s (permutedBlocks 1 π) (permutedParameter 1 s)}
    (hA : IsIntertwiningIntegral μ 1 π s A) (f : induced T B π s) : A f = f := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let : MeasurableSpace (StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B 1)) := borel _
  apply Subtype.ext
  apply Subtype.ext
  funext g
  have hEval := hasIntegral_eq_eval_of_le B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (B.isClosed_leviSubgroup F.Carrier)
    (le_of_eq targetRadical_one) (embeddedInducing T B π s)
    (inversionMeasure_one_univ (T := T) μ) (hA f) g
  have hEval' : (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) (Equiv.refl _)).symm
      (inducedEval (A f) (weylRepresentative B 1 * g)) = inducedEval f g := hEval
  change inducedEval (A f) g = inducedEval f g
  rw [PiTensorProduct.reindex_refl, weylRepresentative_one, one_mul] at hEval'
  exact hEval'

variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}

/-- The identity permutation admits a normalized presentation regular everywhere and
bijective at every parameter. -/
theorem exists_identity_presentation (hunn : UnnormalizedPresentationExistence.{uF, uV})
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (τ : Equiv.Perm (Fin B.length)) (hτ : τ = 1) :
    ∃ P : RationalFamily π (permutedBlocks τ π) id (permutedParameter τ),
      IsNormalizedPresentation F ψ ν τ π P ∧
        ∀ s, P.IsRegularAt s ∧ Function.Bijective (P.value s) := by
  subst τ
  obtain ⟨P₀, hP₀⟩ := hunn p F ψ ν N B π hπ 1
  refine ⟨P₀, ⟨0, fun _ _ => (1, 0), P₀, ?_, hP₀, ?_⟩, ?_⟩
  · intro ij hij
    simp [permutationInversions_one] at hij
  · intro s
    simp [normalizingNumerator, normalizingDenominator, permutationInversions_one]
  · obtain ⟨c, hc⟩ := hP₀
    intro s
    have h := hc s (by simp [permutationInversions_one])
    refine ⟨h.1, ?_⟩
    let := F.canonicalTopologicalData.topology
    let : MeasurableSpace F.Carrier := borel _
    have hvalue (f : induced F.canonicalTopologicalData B π s) : P₀.value s f = f :=
      intertwiningIntegral_one_apply h.2 f
    refine ⟨fun f g hfg => (hvalue f).symm.trans (hfg.trans (hvalue g)), fun f => ⟨f, hvalue f⟩⟩

end Langlands.NormalizedIntertwining
