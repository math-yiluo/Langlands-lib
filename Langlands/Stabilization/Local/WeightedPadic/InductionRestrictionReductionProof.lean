import Langlands.Stabilization.Local.WeightedPadic.InductionRestrictionReduction
import Langlands.Stabilization.Local.WeightedPadic.InductionExtensionProof
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationReduction
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof
import Langlands.Stabilization.Local.WeightedPadic.CompositeRadicalProof
import Langlands.Stabilization.Local.WeightedPadic.CompositeSourceLeviProof
import Langlands.Stabilization.Local.WeightedPadic.SemistandardCompactProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedStagesProof
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly

/-! # Restriction of polynomial traces, filtrations and levels -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis BaseChange
open HarishChandraSchwartz HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
open private Generation.uniformLevel from
  Langlands.Stabilization.Local.WeightedPadic.InductionGenerationReduction
open private CompactInduction.extK from
  Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof

universe u
namespace Restriction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M N : SourceSpace F}
  {E D : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {L : SourceLevi X M} {Q : SourceLevi M N} {I : Dist M →ₗ[ℂ] Dist X}

private theorem composite (L : SourceLevi X M) (Q : SourceLevi M N) :
    ∃ P : SourceLevi X N, SameComposite P L Q ∧ RadicalProduct P L Q := by
  obtain ⟨_, i, hi⟩ := exists_maximalSplitTorus X.G
  obtain ⟨K, hK, _⟩ := semistandardCompact X.D.reductive i hi
  obtain ⟨P, hc, hr, _⟩ := compositeSourceLevi L Q K hK.maximal.1 hK.maximal.2.1
    (fun J g => hK.factor J g)
  exact ⟨P, hc, hr⟩

private theorem at_zero (hX : AdmissibleCharacter X) (hM : AdmissibleCharacter M)
    (hI : IsInduction.{u} L I) (e : Weighted.HeightImage M.α ≃+ Λ) (he : FullLattice Λ)
    (π : TemperedOmega.{u} M) R A (hR : SameRestriction L e π R) (hA : Induces L e π R A) :
    I π.trace = inducingTrace (M := X) A 0 := by
  rw [← TraceOrbitReduction.traceAt_zero e π]
  exact inductionExtension hX hM L I hI e he π R A hR hA 0

private theorem stages (hX : AdmissibleCharacter X) (hM : AdmissibleCharacter M)
    (hI : IsInduction.{u} L I) (e : Weighted.HeightImage M.α ≃+ Λ) (he : FullLattice Λ)
    {P : SourceLevi X N} (hc : SameComposite P L Q) (hr : RadicalProduct P L Q)
    {d : Weighted.HeightImage N.α ≃+ Γ} {τ : TemperedOmega.{u} N} {s : RealTorus Γ}
    {π : TemperedOmega.{u} M} (B : InnerModel Q d τ s π) R A (hA : Induces P d τ R A) :
    I π.trace = inducingTrace (M := X) A s := by
  have hind := twistedInduction.{u,0,0} L e π hX he
  obtain ⟨S, hS, _⟩ := hind.1
  obtain ⟨C, hC, _⟩ := (hind.2 S hS).1
  rw [at_zero hX hM hI e he π S C hS hC]
  obtain ⟨_, hu, hp⟩ := compositeRadical hc hr
  obtain ⟨T, _, hT, ho, _⟩ := twistedStages B hc hr
    (StageNormalization.of_roots e d s hu hp) S C R A hC hA
  have h (g) : T.toLinearMap.comp (C.ρ 0 g) = (A.ρ s g).comp T.toLinearMap :=
    LinearMap.ext (hT g)
  let U := Representation.Equiv.mk T h
  have hU : U.toLinearEquiv.conj (C.origin 0) = A.origin s := by
    apply LinearMap.ext
    intro f
    obtain ⟨g, rfl⟩ := T.surjective f
    change T (C.origin 0 (T.symm (T g))) = A.origin s (T g)
    rw [T.symm_apply_apply, ho]
  have ht := twistedDistribution_eq_of_equivalent X.D.dg (C.admissible 0) (A.admissible s)
    U (C.origin 0)
  rw [hU] at ht
  exact ht.symm

private theorem family (hX : AdmissibleCharacter X) (hM : AdmissibleCharacter M)
    (hI : IsInduction.{u} L I) (e : Weighted.HeightImage M.α ≃+ Λ) (he : FullLattice Λ)
    (Q : SourceLevi M N) (d : Weighted.HeightImage N.α ≃+ Γ) (hd : FullLattice Γ)
    (τ : TemperedOmega.{u} N) R A (hR : SameRestriction Q d τ R) (hA : Induces Q d τ R A)
    (ht : ∀ s, (SmoothRep.of (A.ρ s) (A.admissible s).1).HasFiniteLength ∧
      (∃ b : InvariantPositiveForm (A.ρ s), ∀ v w, b.inner (A.origin s v) (A.origin s w) =
        b.inner v w) ∧ TemperedConstituents M (SmoothRep.of (A.ρ s) (A.admissible s).1)) :
    ∃ P : SourceLevi X N, ∃ S C, SameRestriction P d τ S ∧ Induces P d τ S C ∧
      ∀ s, I (inducingTrace (M := M) A s) = inducingTrace (M := X) C s := by
  obtain ⟨π, hπ, hB⟩ := realizesWithModel twistedInduction hM hd hR hA ht
  obtain ⟨P, hc, hr⟩ := composite L Q
  have hind := twistedInduction.{u,0,0} P d τ hX hd
  obtain ⟨S, hS, _⟩ := hind.1
  obtain ⟨C, hC, _⟩ := (hind.2 S hS).1
  refine ⟨P, S, C, hS, hC, ?_⟩
  intro s
  obtain ⟨B⟩ := hB s
  rw [inducingTrace, ← hπ s]
  exact stages hX hM hI e he hc hr B S C hC

omit [CharZero F] in
private theorem levels (hM : AdmissibleCharacter M) (L : SourceLevi X M)
    (e : Weighted.HeightImage M.α ≃+ Λ) (he : FullLattice Λ) (H : Level X) :
    ∃ K : Level M, ∀ (τ : TemperedOmega.{u} M) (π : TemperedOmega.{u} X),
      InnerModel L e τ 0 π → NoFixed M K τ → NoFixed X H π := by
  let C : Generation.Chart X := {
    N := M, character := hM, Q := L, space := E, lattice := Λ, full := he, d := e }
  obtain ⟨K, hK⟩ := Generation.uniformLevel C H
  refine ⟨K, ?_⟩
  intro τ π B hτ v hv
  apply B.T.injective
  rw [map_zero]
  apply CompactInduction.extK L e τ
  intro k hk
  change (B.T v).val k = 0
  apply hτ
  intro m
  obtain ⟨hf, hg⟩ := hK m.val m.property
  let g : H.toSubgroup := ⟨k⁻¹ * L.L.chart.i m.val * k, hg k hk⟩
  have h := B.translate g.val v k
  have hm : inducingFactor L e 0 m.val = 1 := hf 0
  rw [hv g, show k * g.val = L.L.chart.i m.val * (1 : L.L.chart.U).val * k by
    simp [g, ← mul_assoc], (B.T v).property.2, hm, one_smul] at h
  exact h.symm

end Restriction

/-- Transfer the two spans and polynomiality using the compact realization of
induction, assuming the normalized action preserves tempered pairs. -/
theorem inductionRestrictionReduction : InductionRestrictionReduction.{u} := by
  intro ht F _ _ _ _ _ X M hX hM _ L I hI
  obtain ⟨he, ⟨e⟩⟩ := (rationalHeights.{0,0} L).1.2.2
  refine ⟨?_, ?_, ?_⟩
  · suffices proper.{u} M ≤ (below.{u} X (Lie.dimension M.G)).comap I from fun _ hx => this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨N, Q, hdim, hN, D, aD, mD, Γ, d, hd, τ, hi, R, A, hR, hA, s, rfl⟩
    obtain ⟨P, S, C, hS, hC, eq⟩ := Restriction.family hX hM hI e he Q d hd τ R A hR hA
      (ht hM Q d hd τ R A hR hA)
    exact Submodule.subset_span
      ⟨N, P, hdim, hN, D, aD, mD, Γ, d, hd, τ, hi, S, C, hS, hC, s, eq s⟩
  · intro H
    obtain ⟨K, hK⟩ := Restriction.levels.{u} hM L e he H
    refine ⟨K, ?_⟩
    suffices blind.{u} M K ≤ (blind.{u} X H).comap I from fun _ hx => this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨τ, hτ, rfl⟩
    have hind := twistedInduction.{u,0,0} L e τ hX he
    obtain ⟨R, hR, _⟩ := hind.1
    obtain ⟨A, hA, _⟩ := (hind.2 R hR).1
    obtain ⟨π, hπ, hB⟩ := realizesWithModel twistedInduction hX he hR hA
      (ht hX L e he τ R A hR hA)
    obtain ⟨B⟩ := hB 0
    exact Submodule.subset_span ⟨π 0, hK τ (π 0) B hτ,
      (Restriction.at_zero hX hM hI e he τ R A hR hA).trans (hπ 0).symm⟩
  · intro a ha N Q hN D _ _ Γ d hd τ hi R A hR hA
    obtain ⟨P, S, C, hS, hC, eq⟩ := Restriction.family hX hM hI e he Q d hd τ R A hR hA
      (ht hM Q d hd τ R A hR hA)
    change (fun s => a (I (inducingTrace (M := M) A s))) ∈ phaseSpan Γ
    simp_rw [eq]
    exact ha P hN d hd τ hi S C hS hC

end Langlands.Stabilization.Local.WeightedPadic.TraceImage
