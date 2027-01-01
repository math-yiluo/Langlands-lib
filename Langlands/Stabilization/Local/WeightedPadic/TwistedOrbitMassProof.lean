import Langlands.Stabilization.Local.WeightedPadic.SingularOrbitalReduction
import Langlands.TraceFormula.Local.EquisingularJRaoProof
import Langlands.TraceFormula.Local.TwistedCentralizerReductiveProof
import Langlands.TraceFormula.Local.RaoLogarithmProof
import Langlands.TraceFormula.Local.RaoLieStructureProof
import Langlands.TraceFormula.Local.RaoCocharacterProof
import Langlands.GroupScheme.Dynamic.ImproperParabolic
import Langlands.TraceFormula.GeometricKernel.JordanProof
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionBasic
import Langlands.Analysis.Local.NormalSubgroupModularCharacter
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientComplex
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCentralKernelStep

/-! # Compatible measures on arbitrary twisted rational orbits -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Topology
open scoped CategoryTheory.MonObj NNReal ENNReal CompactlySupported

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open TraceFormula.Local TraceFormula.GeometricKernel Endoscopy.Weighted.Unramified
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace TwistedMass

section Measures

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

/-- Normalize a nonzero invariant measure on a left quotient. Left invariance of
right Haar measure on the subgroup follows by translating a nonzero test integral. -/
theorem normalize (H : Subgroup G) (hH : IsClosed (H : Set G))
    (ν : Measure (LeftQuotient H)) [ν.Regular] (hne : ν ≠ 0)
    (hi : ∀ g : G, MeasurePreserving (rightTranslate H g) ν ν) :
    ∃ (m : OrbitMeasure dg H) (c : ℝ≥0), m.ν = c • ν := by
  let := leftQuotient_t2Space H hH
  let := leftQuotient_locallyCompactSpace H
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  let dh : Measure H := haar
  let ρ := rightQuotientLift H hH dh.inv ν
  have : ρ.IsMulRightInvariant := rightQuotientLift_rightInvariant H hH dh.inv ν hi
  obtain ⟨φ, hφ⟩ := exists_compact_integral_ne_zero ν hne
  obtain ⟨f, hf, -⟩ := exists_positiveLifting_of_isMulRightInvariant H hH dh.inv φ
  have havg : quotientAverageRealPositive H hH dh.inv f = φ := by
    ext q
    exact Quotient.inductionOn q hf
  have htest : (∫ x, f x ∂ρ) ≠ 0 := by
    rw [show ρ = rightQuotientLift H hH dh.inv ν from rfl,
      integral_rightQuotientLift, havg]
    exact hφ
  have : NeZero ρ.inv := ⟨by
    intro hz
    apply htest
    rw [← Measure.inv_inv ρ, hz]
    simp [Measure.inv_def]⟩
  have : ρ.IsOpenPosMeasure := by
    have h : ρ.inv.inv.IsOpenPosMeasure := inferInstance
    rwa [Measure.inv_inv] at h
  obtain ⟨c, hc, heq⟩ := exists_eq_smul_of_isMulRightInvariant ρ dg
  have : ρ.IsMulLeftInvariant := by
    obtain ⟨a, -, ha⟩ := exists_eq_smul_of_isMulRightInvariant dg ρ
    rw [ha]
    infer_instance
  have hmod (h : H) : modularCharacter h⁻¹ = 1 := by
    let t : C_c(G, ℝ) := f.comp (Homeomorph.mulLeft h.val).toCocompactMap
    have ht : quotientAverageRealPositive H hH dh.inv t = (modularCharacter h⁻¹ : ℝ) • φ := by
      rw [← havg]
      ext q
      induction q using Quotient.inductionOn with
      | h x =>
        change (∫ k : H, f (h.val * (k.val * x)) ∂dh.inv) =
          (modularCharacter h⁻¹ : ℝ) * ∫ k : H, f (k.val * x) ∂dh.inv
        simpa only [Subgroup.coe_mul, mul_assoc] using
          integral_mul_left_invHaar dh h (fun k : H => f (k.val * x))
    have ht' : (∫ x, t x ∂ρ) = ∫ x, f x ∂ρ := integral_mul_left_eq_self f h.val
    rw [show ρ = rightQuotientLift H hH dh.inv ν from rfl,
      integral_rightQuotientLift, ht, integral_rightQuotientLift, havg] at ht'
    change (∫ q, (modularCharacter h⁻¹ : ℝ) * φ q ∂ν) = _ at ht'
    rw [integral_const_mul] at ht'
    exact NNReal.coe_injective (mul_right_cancel₀ hφ (ht'.trans (one_mul _).symm))
  have : dh.inv.IsMulLeftInvariant := ⟨fun h => by rw [map_mul_left_invHaar, hmod, one_smul]⟩
  have : dh.inv.IsHaarMeasure := {}
  have : (c • ν).Regular := Measure.Regular.smul ENNReal.coe_ne_top
  refine ⟨⟨hH, dh.inv, c • ν, ?_⟩, c, rfl⟩
  refine ⟨smul_ne_zero hc hne, inferInstance, fun g => ?_, ?_, ?_⟩
  · exact ⟨(hi g).measurable, by rw [Measure.map_smul _ (hi g).measurable.aemeasurable, (hi g).map_eq]⟩
  · intro u hu hu'
    exact quotientAverage_integrable_of_real H dh.inv (quotientAverageRealPositive H hH dh.inv)
      (fun _ _ => rfl) _ u hu hu' (integrable_subgroup_mul_of_hasCompactSupport H hH dh.inv u hu hu')
  · intro u hu hu'
    refine integral_quotientAverage_of_real H dh.inv (quotientAverageRealPositive H hH dh.inv)
      (fun _ _ => rfl) dg _ ?_ u hu hu'
      (integrable_subgroup_mul_of_hasCompactSupport H hH dh.inv u hu hu')
    intro v
    rw [heq, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      show ρ = rightQuotientLift H hH dh.inv ν from rfl, integral_rightQuotientLift]

/-- Pull an invariant orbit measure back to the full stabilizer quotient.
Only the image measure needs to be finite on compact sets of the ambient group. -/
theorem of_invariant (C : TwistedSpace G G) (hC : C.IsTopological) (p : G)
    (N : Measure G) [IsFiniteMeasureOnCompacts N] (hne : N ≠ 0)
    (horb : ∀ᵐ y ∂N, ∃ g, C.conj g p = y) (hi : ∀ g, N.map (C.conj g) = N) :
    ∃ m : OrbitMeasure dg (C.centralizer p), ∀ K : Set G, IsCompact K →
      m.ν (cosetOrbit C p le_rfl ⁻¹' K) < ⊤ := by
  have hconj := RaoOrbit.continuous_conj C hC
  have hcg : ∀ g : G, Continuous (C.conj g) := fun g =>
    hconj.comp (continuous_const.prodMk continuous_id)
  have ho : Continuous (fun g => C.conj g p) :=
    hconj.comp (continuous_id.prodMk continuous_const)
  have hAc : IsClosed (C.centralizer p : Set G) := isClosed_eq ho continuous_const
  let : T2Space (LeftQuotient (C.centralizer p)) := leftQuotient_t2Space _ hAc
  let : LocallyCompactSpace (LeftQuotient (C.centralizer p)) :=
    leftQuotient_locallyCompactSpace _
  let : SecondCountableTopology (LeftQuotient (C.centralizer p)) :=
    (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  let e := cosetOrbit C p le_rfl
  have hec : Continuous e :=
    (leftQuotient_isOpenQuotientMap _).isQuotientMap.continuous_iff.mpr ho
  have he : MeasurableEmbedding e :=
    RaoOrbit.measurableEmbedding_of_continuous_injective hec (RaoOrbit.orbit_injective C p)
  let N' := N.comap e
  have : IsFiniteMeasureOnCompacts N' := IsFiniteMeasureOnCompacts.comap' N hec he
  have : N'.Regular := inferInstance
  have hmapN' : N'.map e = N := by
    rw [show N' = N.comap e from rfl, he.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [horb] with y hy
    obtain ⟨g, hg⟩ := hy
    exact ⟨leftQuotientMap _ g, hg⟩
  have hne' : N' ≠ 0 := by
    intro hz
    exact hne (by rw [← hmapN', hz, Measure.map_zero])
  have hi' : ∀ g : G, MeasurePreserving (rightTranslate _ g) N' N' := by
    intro g
    refine ⟨(rightTranslate _ g).continuous.measurable, he.map_injective ?_⟩
    have hE : e ∘ rightTranslate _ g = C.conj g ∘ e := by
      funext q
      induction q using Quotient.inductionOn with
      | h k => exact C.conj_mul k g p
    rw [Measure.map_map he.measurable (rightTranslate _ g).continuous.measurable, hE,
      ← Measure.map_map (hcg g).measurable he.measurable, hmapN', hi g]
  obtain ⟨m, c, hm⟩ := normalize dg _ hAc N' hne' hi'
  refine ⟨m, fun K hK => ?_⟩
  rw [hm, Measure.smul_apply, ← Measure.map_apply he.measurable hK.measurableSet, hmapN']
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hK.measure_lt_top

end Measures

/-- A fixed unipotent point belongs to the neutral part of the fixed group.
Take its unique unipotent root of order the size of the rational component group. -/
theorem neutral {F : Type} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {θ : G ≅ G} {s z : rationalPoints G} (A : SemisimpleModel θ s)
    (hu : IsUnipotentSection z) (hfix : rationalPoints.map (adjointAt θ s).hom z = z) :
    z ∈ neutralPoints A.i := by
  let n := Nat.card (IdentityComponent.RationalComponentQuotient A.Z)
  have hn : 0 < n := Nat.card_pos
  obtain ⟨v, ⟨hv, hvn⟩, hvuniq⟩ := existsUnique_unipotent_root hu hn
  have hfv : rationalPoints.map (adjointAt θ s).hom v = v :=
    hvuniq _ ⟨hv.map_of_hom _, by rw [← map_pow, hvn, hfix]⟩
  have hr : v ∈ (SubgroupFunctor.range A.i).carrier (Over.mk (𝟙 _)) := by
    rw [A.represents.2, mem_endomorphismFixedSubgroup]
    exact hfv
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp hr
  change rationalPoints.map A.i w = v at hw
  have hw' : w ^ n ∈ IdentityComponent.rationalIdentitySubgroup A.Z := by
    rw [← IdentityComponent.ker_rationalComponentProjection, MonoidHom.mem_ker, map_pow]
    exact pow_card_eq_one'
  obtain ⟨t, ht⟩ := (IdentityComponent.mem_rationalIdentitySubgroup A.Z _).mp hw'
  change rationalPoints.map (identityComponentι A.Z) t = w ^ n at ht
  refine ⟨t, ?_⟩
  rw [rationalPoints_map_comp, ht, map_pow, hw, hvn]

open Endoscopy.Weighted Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie

set_option maxHeartbeats 2000000 in
/-- Construct an invariant measure from the Rao density in the connected
centralizer of the semisimple part, then normalize on the full quotient. -/
theorem of_jordan {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) {θ : G ≅ G} (hθ : FiniteGeometricOuterOrder θ)
    {s z : rationalPoints G} (A : SemisimpleModel θ s)
    (hz : z ∈ neutralPoints A.i) (hu : IsUnipotentRational z)
    {J : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom J.X.hom]
    (hJ : IsConnectedReductive J) (j : J ⟶ G) (hj : IsClosedSubgroup j)
    (hr : (rationalPoints.map j).range = neutralPoints A.i)
    (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] :
    ∃ m : OrbitMeasure dg ((rationalTwist θ).centralizer (z * s)),
      ∀ K, IsCompact K → m.ν (cosetOrbit (rationalTwist θ) (z * s) le_rfl ⁻¹' K) < ⊤ := by
  have : Smooth J.X.hom := hJ.smooth
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have : IsClosedImmersion j.hom.hom.left := hj
  let f := rationalPoints.map j
  have hf : IsClosedEmbedding f := isClosedEmbedding_rationalPointMap F j.hom.hom
  have hA := schemeCentralizer G θ s A.Z A.i A.represents
  have hmem (y : rationalPoints J) : f y ∈ neutralPoints A.i := by
    rw [← hr]
    exact ⟨y, rfl⟩
  have hfix (y : rationalPoints J) : (f y)⁻¹ * s * rationalPoints.mapEquiv θ (f y) = s :=
    hA.2.1 (hmem y)
  obtain ⟨z₀, hz₀⟩ : z ∈ (rationalPoints.map j).range := hr.symm ▸ hz
  obtain ⟨X, hexp, hn⟩ := raoLogarithm j hj z₀ (hz₀.symm ▸ hu)
  obtain ⟨⟨β, hsymm, hnd, hinv, hg⟩, htr⟩ := raoLieStructure hJ
  obtain ⟨χ, hχ⟩ : ∃ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ J,
      (∃ Y, IsSl2Triple (Lie.cocharacterLieVector χ) X Y) ∨
        (X = 0 ∧ Lie.cocharacterLieVector χ = 0) := by
    rcases htr X hn with hx | ⟨H, Y, ht⟩
    · refine ⟨Dynamic.trivialCocharacter J, Or.inr ⟨hx, ?_⟩⟩
      apply Additive.toMul.injective
      apply Subtype.ext
      exact Dynamic.comp_trivialCocharacter J (Lie.gmInfinitesimal (1 : F)).val
    · obtain ⟨χ, hχ⟩ := raoCocharacter H X Y ht
      exact ⟨χ, Or.inl ⟨Y, hχ.symm ▸ ht⟩⟩
  let P := (Dynamic.parabolic χ).rationalPoints
  obtain ⟨α, _, O, D, E, hP, ho, hD, hE, hOrg, ha⟩ :=
    TwistedRao.density_data χ X β hsymm hnd hinv (fun q _ => hg q) hχ z₀ hexp
  obtain ⟨hQ, σ, hσ, hne, horb, hcov⟩ := TwistedRao.orbit_measure f hf P hP ho hD hE
    z₀ hOrg ha (rationalPoints.mapEquiv θ) s hfix (rationalTwist_isTopological θ)
  change f z₀ = z at hz₀
  rw [hz₀] at horb
  have hbound : ∀ S : Set (rationalPoints G), IsCompact S →
      ∃ K : Set (rationalPoints G), IsCompact K ∧
        ∀ g, (rationalTwist θ).conj g (z * s) ∈ S → ∃ q : P.map f, q.val⁻¹ * g ∈ K := by
    intro S hS
    obtain ⟨T, hT, hsT⟩ := (OrbitalMass.rational_control hG hθ A hz hu).2 S hS
    have hproper := semisimpleOrbitProper G hG θ hθ s A hA.2.1
    have : CompactSpace (LeftQuotient P) :=
      (BruhatTits.dynamicParabolicQuotientCompact F J hJ χ).2
    have hH : IsClosed (neutralPoints A.i : Set (rationalPoints G)) := by
      rw [← hr]
      exact hf.isClosed_range
    obtain ⟨K, hK, hk⟩ := TwistedRao.shrink_compact f hf.continuous P hP hr
      (hproper.isCompact_preimage hT) hH
    exact ⟨K, hK, fun g h => hk g (hsT g h)⟩
  obtain ⟨N, hN, hfin, hsupport, hi⟩ := TwistedAveraging.average (rationalTwist θ)
    (rationalTwist_isTopological θ) (z * s) dg (P.map f) hQ σ hne horb hcov hbound
  exact of_invariant dg (rationalTwist θ) (rationalTwist_isTopological θ) (z * s)
    N hN hsupport hi

end TwistedMass

set_option maxHeartbeats 800000 in
/-- Local finiteness of unweighted twisted orbital measures at every rational point. -/
theorem twistedOrbitMass : TwistedOrbitMassStatement := by
  intro F _ _ _ _ _ M x
  have : M.D.dg.IsMulRightInvariant :=
    HarishChandraSchwartz.rationalHaar_isMulRightInvariant M.D.reductive M.D.dg
  obtain ⟨s, ⟨hs, z, hu, hx, he⟩, -⟩ :=
    existsUnique_semisimplePart F M.G M.D.reductive M.α x
  have hfix : rationalPoints.map (adjointAt M.α s).hom z = z := by
    rw [rationalPoints_map_adjointAt_hom, ← he, hx, mul_inv_cancel_right]
  obtain ⟨Z, _, _, i, hi, -⟩ := exists_smooth_fixedModel M.G (adjointAt M.α s).hom
  let A : SemisimpleModel M.α s := ⟨hs, Z, i, hi⟩
  have hz := TwistedMass.neutral A hu hfix
  obtain ⟨hj, hJ⟩ := twistedCentralizerReductive M.D.reductive M.D.finiteOrder A
  have : IsAffineHom (identityComponent A.Z).X.hom := hJ.isAffineHom
  subst x
  exact ⟨_, le_rfl, TwistedMass.of_jordan M.D.reductive M.D.finiteOrder A hz hu hJ
    (identityComponentι A.Z ≫ A.i) hj rfl M.D.dg⟩

end Langlands.Stabilization.Local.WeightedPadic
