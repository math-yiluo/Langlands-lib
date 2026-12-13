import Langlands.Covering.KazhdanPatterson.KPGlobalLiftSpectrum
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.Unramified.IsobaricSpectralUniqueness
import Langlands.TraceFormula.CuspidalHeckeFamilyIsolation

/-! # The lift fibre determined by an outside spectrum -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {n : ℕ} {e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {V : Finset (Global.FinitePlace K)}

open Filter

/-- The outside spectrum determines the entire cuspidal class, and conversely
an attached spectrum outside the test set depends only on this class. -/
theorem kpOutsideSpectrum_eq_iff {i j : KPSphericalCuspidalFamily n r e V} :
    kpOutsideSpectrum i = kpOutsideSpectrum j ↔ i.val.1.isoClass = j.val.1.isoClass := by
  constructor
  · intro hp
    have he : i.val.2.SameEulerPolynomials j.val.2 := by
      have hout : ∀ᶠ v in cofinite, v ∉ V := V.finite_toSet.compl_mem_cofinite
      filter_upwards [hout] with v hv hi hj
      exact congrArg Eigenvalues.eulerPolynomial (congrFun hp ⟨v, hv⟩)
    let C := fun a : KPSphericalCuspidalFamily n r e V =>
      PositiveRankCuspidalClass.ofFixedRank a.val.1.isoClass
    obtain ⟨_, h⟩ := Automorphic.Unramified.cuspidalSpectralRigidity.{0, 0}.2.2 K 1 1
      (fun _ => C i) (fun _ => C j) (fun _ => i.val.2) (fun _ => j.val.2)
      (fun _ => i.property.2.1) (fun _ => j.property.2.1)
      ((IsobaricData.sameEulerPolynomials_finiteSum_one (fun _ : Fin 1 => i.val.2)).symm.trans
        (he.trans (IsobaricData.sameEulerPolynomials_finiteSum_one (fun _ : Fin 1 => j.val.2))))
    exact PositiveRankCuspidalClass.ofFixedRank_injective r (h 0)
  · intro hc
    have h := i.property.2.1
    rw [hc] at h
    funext w
    exact h.eigenvalues_eq j.property.2.1 w.val (fun hw => w.property (i.property.1 hw))
      (fun hw => w.property (j.property.1 hw))

set_option maxHeartbeats 1200000 in
/-- Local component witnesses pass along an equivalence of the whole operator
realizations. The local representation itself is unchanged. -/
theorem IsCuspidalRealizationLocalComponent.of_isoClass_eq
    {S T : CuspidalOperatorRealization K r} {v : Global.FinitePlace K}
    {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (FiniteLocalGL K (r + 1) v) W}
    (h : IsCuspidalRealizationLocalComponent S v π) (hc : S.isoClass = T.isoClass) :
    IsCuspidalRealizationLocalComponent T v π := by
  obtain ⟨E⟩ := (S.isoClass_eq_iff T).mp hc
  let L : (S.realization.localRepresentation v).Equiv (T.realization.localRepresentation v) :=
    Representation.Equiv.mk E.finiteRestriction.toLinearEquiv
      (fun g => E.finiteRestriction.toIntertwiningMap.isIntertwining'
        (FiniteAdelicGL.localInclusion K (r + 1) v g))
  obtain ⟨⟨f, hf⟩, hs⟩ := h
  refine ⟨⟨L.toIntertwiningMap.comp f, ?_⟩, ?_⟩
  · intro hzero
    apply hf
    apply LinearMap.ext
    intro x
    apply L.injective
    change L.toLinearEquiv (f x) = L.toLinearEquiv 0
    rw [LinearEquiv.map_zero]
    exact LinearMap.congr_fun hzero x
  · apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨x, rfl⟩ := L.surjective y
    exact CompactSplitting.intertwiner_mem_isotypicPart π L.toIntertwiningMap
      (show x ∈ CompactSplitting.isotypicPart π (S.realization.localRepresentation v) by
        rw [hs]; exact Submodule.mem_top)

variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K w))}
  {ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker →* rootsOfUnity n K}
  {J : ∀ w : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1 + 1)) (placeCompletion K w))}
  {hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r + 1 + 1) (kpNumberFieldIntegralRings w)}
  {s : ∀ w : KTheory.NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension}
  {hs : ∀ w (x : J w), (s w x).right = x.val}

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
  {σ : RationalGL K (r + 1) →* (D₀).cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D₀ σ)} {hν : IsKPQuotientRightInvariant D₀ σ ν}
  {X : Submodule ℂ (Lp ℂ 2 ν)}
  (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
      (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)
  (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)

/-- A lift at one finite place is invariant under replacing the cuspidal realization
by an equivalent one. -/
theorem IsKPFinitePlaceGlobalLift.of_isoClass_eq {S T : CuspidalOperatorRealization K r}
    {v : Global.FinitePlace K}
    (h : IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S X)
    (heq : S.isoClass = T.isoClass) :
    IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν T X := by
  obtain ⟨Wt, W, _, _, _, _, τt, τ, hiso, hτ, hl⟩ := h
  exact ⟨Wt, W, _, _, _, _, τt, τ, hiso, hτ.of_isoClass_eq heq, hl⟩

/-- The subspaces in a specified set that are discrete with the given coefficient
character and lift to the chosen realization everywhere outside the test set. -/
def kpOutsideLiftFibre (hε : Function.Injective ε)
    (hν : IsKPQuotientRightInvariant D₀ σ ν) (B : Set (Submodule ℂ (Lp ℂ 2 ν)))
    (i : KPSphericalCuspidalFamily n r e V) : Set (Submodule ℂ (Lp ℂ 2 ν)) :=
  {Y | Y ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν ε Y ∧
    ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν i.val.1 Y}

variable {B : Set (Submodule ℂ (Lp ℂ 2 ν))}

set_option hygiene false in
local notation "fibre" => kpOutsideLiftFibre (hν := hν) (hε := hε) (e := e) (V := V) B

/-- Equivalent realizations give the same entire lift fibre. -/
theorem kpOutsideLiftFibre_eq_of_isoClass_eq {i j : KPSphericalCuspidalFamily n r e V}
    (hij : i.val.1.isoClass = j.val.1.isoClass) : fibre i = fibre j := by
  ext Y
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h v hv => (h v hv).of_isoClass_eq hij, fun h v hv => (h v hv).of_isoClass_eq hij.symm⟩

include hcoeff he

/-- For a subspace with a lift, its remaining lift conditions are exactly the
matching of the outside spectra. -/
theorem kpOutsideLiftFibre_mem_iff {i j : KPSphericalCuspidalFamily n r e V}
    (hi : X ∈ fibre i) : X ∈ fibre j ↔ kpOutsideSpectrum i = kpOutsideSpectrum j := by
  constructor
  · intro hj
    exact kpOutsideSpectrum_eq_of_lifts hcoeff he (i := i) (i' := j) hi.2.2 hj.2.2
  · intro hp
    rw [← kpOutsideLiftFibre_eq_of_isoClass_eq (i := i) (j := j) (kpOutsideSpectrum_eq_iff.mp hp)]
    exact hi

/-- The parameter of a subspace admitting at least one simultaneous lift. -/
def kpOutsideLiftSpectrum (h : ∃ i, X ∈ fibre i) : {v // v ∉ V} → Eigenvalues (r + 1) :=
  kpOutsideSpectrum h.choose

/-- The assigned parameter matches a given cuspidal family member exactly when
the subspace belongs to that member's lift fibre. -/
theorem kpOutsideLiftSpectrum_eq_iff (h : ∃ i, X ∈ fibre i)
    (j : KPSphericalCuspidalFamily n r e V) :
    kpOutsideLiftSpectrum h = kpOutsideSpectrum j ↔ X ∈ fibre j :=
  (kpOutsideLiftFibre_mem_iff hcoeff he (j := j) h.choose_spec).symm

end Langlands.KazhdanPatterson
