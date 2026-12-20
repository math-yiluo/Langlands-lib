import Langlands.Covering.KazhdanPatterson.KPTraceIdeleKernel
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCentre

/-! # Triviality on roots of unity at one remaining place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open Global Automorphic NumberField IsDedekindDomain KTheory
open scoped Classical

/-- A principal idele supported on roots of unity detects any single local obstruction. -/
theorem lastPlace_torsion {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (f : Ideles K →* ℂˣ) (hf : Continuous f)
    (hp : ∀ a, f (Global.diagonalUnits K a) = 1) (w : KTheory.NumberFieldPlace K)
    (h : ∀ v, v ≠ w → ∀ a : (placeCompletion K v)ˣ, a ^ n = 1 → f (kpPlaceIdeleInclusion v a) = 1)
    (a : (placeCompletion K w)ˣ) (ha : a ^ n = 1) : f (kpPlaceIdeleInclusion w a) = 1 := by
  let e := (kpAdeleEval w).comp (algebraMap K (Adeles K))
  let b : rootsOfUnity n (placeCompletion K w) := ⟨a,(mem_rootsOfUnity _ _).mpr ha⟩
  let z := (rootsOfUnityEquivOfRingHom e hζ).symm b
  let x := Global.diagonalUnits K z.val
  have hx : x ^ n = 1 := by
    unfold x
    rw [← map_pow,(mem_rootsOfUnity _ _).mp z.property,map_one]
  have hw : kpTraceIdeleComponent w x = a := by
    apply Units.ext
    rw [kpTraceIdeleComponent_val]
    exact rootsOfUnityEquivOfRingHom_symm_apply e hζ b
  let F := fun v => f (kpPlaceIdeleInclusion v (kpTraceIdeleComponent v x))
  have ht : HasProd F (f x) := (hasProd_kpPlaceIdeleInclusion x).map f hf
  have hs : HasProd F (F w) := hasProd_single w (fun v hv => h v hv _ (by rw [← map_pow,hx,map_one]))
  rw [← hw]
  exact (hs.unique ht).trans (hp _)

open Langlands.Automorphic.ContinuousRationalFunctions
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
private local instance scalarCentralRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralFormsAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance scalarCentralStableAddCommGroup (n : ℕ) :
    AddCommGroup (StableAutomorphicFunctions K n) := Submodule.addCommGroup _
private local instance scalarCentralRealizationAddCommGroup {d : ℕ} (S : OperatorRealization K d) :
    AddCommGroup S.Space := Submodule.addCommGroup _

def KPLastPlaceTorsionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (r n : ℕ) [NeZero n] (_hζ : (primitiveRoots n K).Nonempty)
    (S : CuspidalOperatorRealization K r) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ),
    S.HasCentralCharacter χ → IsCuspidalRealizationSphericalAtInfinity S →
    ∀ (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
      (w : Global.FinitePlace K),
      (∀ v, v ≠ w → (∃ φ : S.realization.Space, φ ≠ 0 ∧
        ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.realization.localRepresentation v k φ = φ) ∨
        (∀ b : rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion,
          kpTraceLocalCharacter v χ (e v) b.val = 1)) →
      ∀ b : rootsOfUnity n (HeightOneSpectrum.adicAbv K w).Completion, kpTraceLocalCharacter w χ (e w) b.val = 1

theorem kpLastPlaceTorsion : KPLastPlaceTorsionStatement := by
  intro K _ _ _ r n _ hζ S χ hχ hinf e w h b
  let f := (centralIdeleCharacter K χ).toMonoidHom
  have hl (v : KTheory.NumberFieldPlace K) (hv : v ≠ .inl w) (a : (placeCompletion K v)ˣ)
      (ha : a ^ n = 1) : f (kpPlaceIdeleInclusion v a) = 1 := by
    cases v with
    | inl v =>
      rw [kpPlaceIdeleInclusion_inl]
      change (HeightOneSpectrum.adicAbv K v).Completionˣ at a
      change a ^ n = 1 at ha
      let u := Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom a
      have hu : u ^ n = 1 := by unfold u; rw [← map_pow,ha,map_one]
      rcases h v (fun he => hv (congrArg Sum.inl he)) with hs|hs
      · exact centralIdeleCharacter_finite_torsion_of_spherical hχ v (NeZero.ne n) hs u hu
      let c := Units.map (e v).toMonoidHom u
      have hc : c ∈ rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion := by
        rw [mem_rootsOfUnity]
        unfold c
        rw [← map_pow,hu,map_one]
      have hh := hs ⟨c,hc⟩
      change f (finiteIdeleInclusion K v (Units.map (e v).symm.toMonoidHom c)) = 1 at hh
      rwa [show Units.map (e v).symm.toMonoidHom c = u from Units.ext ((e v).symm_apply_apply u.val)] at hh
    | inr v =>
      change (NumberField.InfinitePlace.Completion v)ˣ at a
      change a ^ n = 1 at ha
      refine (congrArg f (kpPlaceIdeleInclusion_inr v a)).trans ?_
      let u := Units.map (InfiniteAdeleRing.ofCompletion v) a
      have hu : u ^ n = 1 := by unfold u; rw [← map_pow,ha,map_one]
      rw [show infiniteIdeleInclusion K v a = infiniteIdelesInclusion K u from Units.ext rfl]
      exact centralIdeleCharacter_infinite_torsion_of_spherical hχ (NeZero.ne n) hinf u hu
  let u := Units.map (e w).symm.toMonoidHom b.val
  let a := Units.map (finitePlaceCompletionRingEquiv w).symm.toMonoidHom u
  have ha : a ^ n = 1 := by
    unfold a u
    rw [← map_pow, ← map_pow,(mem_rootsOfUnity _ _).mp b.property,map_one,map_one]
  have ht := lastPlace_torsion hζ f (centralIdeleCharacter K χ).continuous
    (centralIdeleCharacter_principal K χ) (.inl w) hl a ha
  have hh := (congrArg f (kpPlaceIdeleInclusion_inl w a)).symm.trans ht
  change f (finiteIdeleInclusion K w (Units.map (finitePlaceCompletionRingEquiv w).toMonoidHom a)) = 1 at hh
  rwa [show Units.map (finitePlaceCompletionRingEquiv w).toMonoidHom a = u from
    Units.ext ((finitePlaceCompletionRingEquiv w).apply_symm_apply u.val)] at hh

end Langlands.KazhdanPatterson
