import Langlands.Endoscopy.Generic.SignedNilConvergence
import Langlands.Endoscopy.Generic.SignedNilContractionProof
import Langlands.Endoscopy.Generic.SignedOrbitModulusProof
import Langlands.Endoscopy.Tempered.GradedCompactProof
import Langlands.Endoscopy.Tempered.IsometryExponentialProof
import Langlands.Endoscopy.Tempered.RelativeConvergenceProof
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Group.OpenHomLeftQuotient

/-! # Transport and convergence of signed nilpotent orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis MulAction ActionOrbital
  Tempered QuotientIntegration QuasiSplitUnitary SignedGrading Filter
open scoped _root_.Topology _root_.Matrix.Norms.Elementwise
universe h

namespace SignedNilConvergence

/-- Work with the given measure and stabilizer, and apply convergence after
transport to the matrix realization. -/
private theorem transport {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {T : Type} [TopologicalSpace T] [T2Space T]
    [MulAction H T] [ContinuousSMul H T]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {Y : Type} [TopologicalSpace Y] [MulAction G Y]
    (e : H ≃ₜ* G) (u : T ≃ₜ Y) (he : ∀ j v, u (j • v) = e j • u v)
    (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (x : T)
    (hr : ∀ [LocallyCompactSpace (stabilizer H x)] [MeasurableSpace (stabilizer H x)]
      [BorelSpace (stabilizer H x)] (ds : Measure (stabilizer H x)) [ds.IsHaarMeasure],
        ds.IsMulRightInvariant)
    (hc : let S := stabilizer G (u x)
          ∀ [MeasurableSpace S] [BorelSpace S] [MeasurableMul S]
            [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
            (ds : Measure S) [ds.IsHaarMeasure] [ds.IsMulRightInvariant]
            (ν : Measure (LeftQuotient S)), IsCompatible S (μ.map e) ds ν →
            (∀ f : SchwartzBruhat Y, Integrable (orbitFunction G (u x) f) ν) ∧
            ∃ D : Distribution Y, ∀ f : SchwartzBruhat Y, D f = orbitalIntegral G (u x) ν f) :
    ∃ D : Distribution T, QuotientOrbital μ x D := by
  let R := stabilizer H x
  let S := stabilizer G (u x)
  have hR : IsClosed (R : Set H) := by
    change IsClosed {j : H | j • x = x}
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  let _ : LocallyCompactSpace R := hR.locallyCompactSpace
  let _ : MeasurableSpace R := _root_.borel _
  let _ : BorelSpace R := ⟨rfl⟩
  let _ : MeasurableSpace S := _root_.borel _
  let _ : BorelSpace S := ⟨rfl⟩
  let _ : MeasurableSpace (LeftQuotient R) := _root_.borel _
  let _ : BorelSpace (LeftQuotient R) := ⟨rfl⟩
  let _ : MeasurableSpace (LeftQuotient S) := _root_.borel _
  let _ : BorelSpace (LeftQuotient S) := ⟨rfl⟩
  let dr : Measure R := Measure.haar
  have hdr : dr.IsMulRightInvariant := hr dr
  have : μ.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨ν,hν⟩ := compatibleMeasureExists R hR μ dr
  have hmem (j : H) : e j ∈ S ↔ j ∈ R := by
    change e j • u x = u x ↔ j • x = x
    rw [← he, u.injective.eq_iff]
  let a := subgroupContinuousMulEquiv e R S hmem
  let b := leftQuotientHomeomorphOfOpenHom e.toMulEquiv.toMonoidHom R S
    (Subgroup.ext fun j => (hmem j).symm) e.continuous e.toHomeomorph.isOpenMap (by
      intro g
      refine ⟨e.symm g,?_⟩
      change g * (e (e.symm g))⁻¹ ∈ S
      rw [e.apply_symm_apply, mul_inv_cancel]
      exact S.one_mem)
  have := a.isHaarMeasure_map dr
  have := isMulRightInvariant_map a dr
  have hc' := isCompatible_map_equiv e R S a (fun _ => rfl) b (fun _ => rfl) μ dr ν hν
  obtain ⟨hint,D,hD⟩ := hc (dr.map a) (ν.map b) hc'
  let p := Hecke.TestFunction.pullback u.symm
  have hfun (f : SchwartzBruhat T) :
      orbitFunction G (u x) (p f) ∘ b = orbitFunction H x f := by
    funext q
    induction q using Quotient.inductionOn with
    | h j =>
      change f (u.symm ((e j)⁻¹ • u x)) = f (j⁻¹ • x)
      rw [← map_inv, ← he, u.symm_apply_apply]
  refine ⟨Distribution.pushforward u.symm D, inferInstance, inferInstance, ν,
    ⟨inferInstance,inferInstance,inferInstance,dr,inferInstance,hdr,hν⟩,?_,?_⟩
  · intro f
    rw [← hfun f]
    exact (integrable_map_equiv b.toMeasurableEquiv _).mp (hint (p f))
  · intro f
    change D (p f) = _
    rw [hD, orbitalIntegral, orbitalIntegral, ← hfun f]
    exact integral_map_equiv b.toMeasurableEquiv _

attribute [local instance] UltrametricMatrix.isUltrametricDist

section
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NontriviallyNormedField E]
  [IsUltrametricDist E]

private local instance supRing : NormedRing (Matrix ι ι E) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι E)),
    (inferInstance : Ring (Matrix ι ι E)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E] :
    NormedAlgebra F (Matrix ι ι E) :=
  { (inferInstance : Algebra F (Matrix ι ι E)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace E] :
    @CompleteSpace (Matrix ι ι E) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → E))
end

attribute [local instance] supRing supAlgebra supComplete

private theorem chart {F E : Type} [NontriviallyNormedField F] [CharZero F]
    [ProperSpace F] [IsUltrametricDist F] [NontriviallyNormedField E] [CompleteSpace E]
    [IsUltrametricDist E] [NormedAlgebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ)
    (Y : Submodule F (Matrix (Fin n) (Fin n) E))
    (hY : ∀ z, z ∈ Y ↔ signedAdjoint σ n z = -z) :
    ∃ e : OpenPartialHomeomorph Y (groupOf σ n), 0 ∈ e.source ∧ e 0 = 1 ∧
      ∀ z ∈ e.source, (e z).val.val = NormedSpace.exp z.val := by
  obtain ⟨h1,hm,-,-,ht,-⟩ := signedTrace σ hσ n
  let S := (signedAdjoint σ n).toContinuousLinearMap
  refine isometryExponential 1 S Y (groupOf σ n) h1 hm ?_ (Eventually.of_forall ?_)
  · intro z
    rw [Units.val_one, mul_one, one_mul, add_eq_zero_iff_eq_neg, hY]
    rfl
  · intro g
    change g ∈ groupOf σ n ↔ signedAdjoint σ n g.val * 1 * g.val = 1
    rw [mem_groupOf_iff_fixed σ hσ, mul_one, ht, ← Units.val_mul, ← Units.val_one,
      Units.val_inj, inv_mul_eq_one]

private theorem compact {F E : Type} [NontriviallyNormedField F] [ProperSpace F]
    [IsUltrametricDist F] [NontriviallyNormedField E] [CharZero E] [IsUltrametricDist E]
    [NormedAlgebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ)
    (d : Matrix (Fin n) (Fin n) E) (hd : signedAdjoint σ n d = -d)
    (W : ℤ → Submodule E (Fin n → E))
    (ht : (⨆ i, W i) = ⊤) (hi : iSupIndep W)
    (hW : W = fun j : ℤ => Module.End.eigenspace d.mulVecLin (j : E)) :
    ∃ P : Subgroup (groupOf σ n), (∀ g, g ∈ P ↔ g.val.val ∈ weightMaps W 0) ∧
      CompactSpace (LeftQuotient P) := by
  subst W
  let _ : ProperSpace E := FiniteDimensional.proper F E
  let w := NormedField.valuation (K := E)
  let G := groupOf σ n
  let K := (GeneralLinearGroup.integralSubgroup (Fin n) w.integer).comap G.subtype
  have hO : IsCompact (w.integer : Set E) := by
    convert isCompact_closedBall (0 : E) 1 using 1
    ext z
    rw [Metric.mem_closedBall, dist_zero_right]
    rfl
  have hs : IsClosed (G : Set (GeneralLinear n E)) := by
    have hθ := continuous_glTwist σ n hσ σ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    convert isClosed_eq hθ continuous_id using 1
    exact Set.ext (fun g => mem_groupOf_iff_fixed σ hσ g)
  have hK : IsCompact (K : Set G) := hs.isClosedEmbedding_subtypeVal.isCompact_preimage
    (GeneralLinearGroup.isCompact_integralSubgroup (Fin n) _ hO)
  have hσO (z : E) (hz : w z ≤ 1) : w (σ z) ≤ 1 := by
    change ‖z‖ ≤ 1 at hz
    change ‖σ z‖ ≤ 1
    rw [NormedAlgebra.norm_eq_spectralNorm F, ← spectralNorm_eq_of_equiv,
      ← NormedAlgebra.norm_eq_spectralNorm]
    exact hz
  refine gradedCompact (coords σ hσ n) K hK (reduces σ hσ n w hσO) (nd σ hσ n)
    (center σ hσ n) _ ht hi ?_
  intro a b hab u hu v hv
  exact orthogonal σ hσ n d hd a b hab u v (Module.End.mem_eigenspace_iff.mp hu)
    (Module.End.mem_eigenspace_iff.mp hv)

end SignedNilConvergence

open SignedNilConvergence

set_option maxHeartbeats 1800000 in
theorem signedNilConvergence : SignedNilConvergenceStatement.{h} := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ T _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _
    σ hσ n ι i he hfix hi hr ha μ _ _ v hv
  obtain ⟨hcont,hmod⟩ := signedOrbitModulus σ hσ n ι i he hfix hi hr ha
  let G := groupOf σ n
  let Y := LinearMap.range i
  have hY : ∀ z, z ∈ Y ↔ signedAdjoint σ n z = -z := hr
  let _ : MulAction G Y := SignedGrading.conjugation σ n Y hσ hY
  let j := ι.codRestrict G (fun a => (mem_groupOf_iff_fixed σ hσ _).mpr
    ((hfix _).mpr ⟨a,rfl⟩))
  have hj : Function.Bijective j := by
    constructor
    · exact fun _ _ h => he.injective (congrArg Subtype.val h)
    · intro g
      obtain ⟨a,ha'⟩ := (hfix _).mp ((mem_groupOf_iff_fixed σ hσ _).mp g.property)
      exact ⟨a, Subtype.ext ha'⟩
  let e₀ := MulEquiv.ofBijective j hj
  let e : H ≃ₜ* G := {
    toMulEquiv := e₀
    continuous_toFun := he.continuous.subtype_mk _
    continuous_invFun := by
      apply he.continuous_iff.mpr
      have hid : (ι ∘ e₀.symm : G → GeneralLinear n E) = Subtype.val := by
        funext g
        exact congrArg Subtype.val (e₀.apply_symm_apply g)
      change Continuous (ι ∘ e₀.symm : G → GeneralLinear n E)
      rw [hid]
      exact continuous_subtype_val }
  let u : T ≃ₜ Y := (LinearEquiv.ofInjective i hi.injective).toContinuousLinearEquiv.toHomeomorph
  have hu (a : H) (b : T) : u (a • b) = e a • u b := Subtype.ext (ha a b)
  let _ : LocallyCompactSpace G := e.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let _ : SecondCountableTopology G := e.toHomeomorph.symm.secondCountableTopology
  let _ : MeasurableSpace G := _root_.borel _
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace Y := _root_.borel _
  let _ : BorelSpace Y := ⟨rfl⟩
  have := e.isHaarMeasure_map μ
  have := isMulRightInvariant_map e μ
  refine transport e u hu μ v (hmod v).2.1 ?_
  let x := u v
  obtain ⟨d,f,hxf,hdx,hdf⟩ := triple σ hσ n Y hY x hv
  let W := fun j : ℤ => Module.End.eigenspace d.val.mulVecLin (j : E)
  obtain ⟨ht,hind,hz,hd,hy⟩ := relativeWeights Y (Algebra.trace F E)
    (comm σ hσ n Y hY) (nondegenerate σ hσ n Y hY) x d f hv hxf hdx hdf
  obtain ⟨P,hP,hc⟩ := SignedNilConvergence.compact σ hσ n d.val ((hY _).mp d.property) W ht hind rfl
  obtain ⟨c,hc₀,hc₁,hrep⟩ := SignedNilConvergence.chart σ hσ n Y hY
  intro S _ _ _ _ _ ds _ _ ν hν
  exact relativeConvergence G Y c (fun _ _ => rfl) hc₀ hc₁ hrep W P hP (Algebra.trace F E)
    (LinearMap.continuous_of_finiteDimensional _) (comm σ hσ n Y hY) hd x hz hy (μ.map e) ds ν hν

end Langlands.Endoscopy.Generic
