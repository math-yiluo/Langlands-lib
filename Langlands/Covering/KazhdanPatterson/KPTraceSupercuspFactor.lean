import Langlands.Covering.KazhdanPatterson.KPTraceSupercuspSlice
import Langlands.Covering.KazhdanPatterson.KPTraceCoverProduct
import Langlands.Global.SplitCoverLeftCosetProjection

/-! # A supercuspidal factor in the adelic covering test -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v w
open scoped CategoryTheory.MonObj NNReal CompactlySupported
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Filter MeasureTheory Topology Langlands.Global Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory.Measure Set
open Langlands.Analysis Langlands.Hecke
open IsDedekindDomain GlobalClassFieldTheory.Reciprocity CoverStandardRadicalLifts
open scoped Classical

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective inl)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  {v : Global.FinitePlace K}

local notation "V" => KTheory.NumberFieldPlace K
local notation "q" => (Sum.inl v : V)
local notation "E" => D.cocycle.Extension

/-- On the restricted product the dependence on one local argument is a scalar
multiple of the specified function, with scalar depending on the other places. -/
def HasCoverFactor (v : Global.FinitePlace K) (f : E → ℂ)
    (u : (D.localCocycle (.inl v)).Extension → ℂ) : Prop :=
  ∀ a : D.RestrictedLocalCovers, ∃ c : ℂ, ∀ b : D.RestrictedLocalCovers,
    (∀ w : V, w ≠ .inl v → b w = a w) → f (D.coverMap b) = c * u (b (.inl v))

omit [NeZero n] in
/-- A restricted tensor product has its prescribed local factor at every finite place. -/
theorem hasCoverFactor_of_finprod (v : Global.FinitePlace K) {f : E → ℂ}
    (u : ∀ w : V, (D.localCocycle w).Extension → ℂ)
    (hf : ∀ a : D.RestrictedLocalCovers, f (D.coverMap a) = ∏ᶠ w, u w (a w))
    (hfin : ∀ a : D.RestrictedLocalCovers, Function.HasFiniteMulSupport (fun w => u w (a w))) :
    HasCoverFactor D v f (u (.inl v)) := by
  intro a
  let S : Finset V := (hfin a).toFinset.erase (.inl v)
  refine ⟨∏ w ∈ S, u w (a w), fun b hb => ?_⟩
  have hs : Function.mulSupport (fun w => u w (b w)) ⊆ (↑(insert (.inl v) S) : Set V) := by
    intro w hw
    by_cases h : w = .inl v
    · simp [h]
    have ha : w ∈ Function.mulSupport (fun w => u w (a w)) := by
      simpa only [Function.mem_mulSupport, hb w h] using hw
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, (hfin a).mem_toFinset.mpr ha⟩)
  rw [hf, finprod_eq_prod_of_mulSupport_subset _ hs, Finset.prod_insert (show Sum.inl v ∉ S from Finset.notMem_erase _ _),
    mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun w hw => congrArg (u w) (hb w (Finset.mem_erase.mp hw).1)

variable {B : Type u} [CommGroup B]
  {τ : CentralTwoCocycle (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) B}
  [TopologicalSpace τ.Extension] [MeasurableSpace τ.Extension]
  (e : (D.localCocycle (.inl v)).Extension ≃* τ.Extension)

omit [NeZero n] in
/-- Pull a local supercusp form back to a factor of the restricted product. -/
theorem HasCoverFactor.supercuspSlices {f : E → ℂ} {u : τ.Extension → ℂ}
    (hf : HasCoverFactor D v f (u ∘ e)) (hu : IsCoverSupercuspForm τ u) :
    HasSupercuspSlices τ ((D.localEmbedding q).comp e.symm.toMonoidHom) f := by
  intro x y
  obtain ⟨a, rfl⟩ := D.coverMap_surjective x
  obtain ⟨b, rfl⟩ := D.coverMap_surjective y
  obtain ⟨c, hc⟩ := hf (a * b)
  have hslice (z : τ.Extension) :
      f (D.coverMap a * D.localEmbedding q (e.symm z) * D.coverMap b) =
        c * u (e (a q) * z * e (b q)) := by
    let m := RestrictedProduct.mulSingle D.liftedLevel q (e.symm z)
    have hm : ∀ w : V, w ≠ q → (a * m * b) w = (a * b) w := by
      intro w hw
      change a w * m w * b w = a w * b w
      rw [show m w = 1 from RestrictedProduct.mulSingle_eq_of_ne _ _ hw, mul_one]
    have h := hc _ hm
    rw [map_mul, map_mul, Function.comp_apply] at h
    change _ = c * u (e (a q * m q * b q)) at h
    rw [show m q = e.symm z from RestrictedProduct.mulSingle_eq_same _ _ _, map_mul, map_mul,
      e.apply_symm_apply] at h
    exact h
  intro P hP N hN hInj dn hdn l t
  change (∫ g : N, f (D.coverMap a * D.localEmbedding q (e.symm (l * g.val * t)) * D.coverMap b) ∂dn) = 0
  simp only [hslice, integral_const_mul]
  apply mul_eq_zero_of_right
  simpa only [mul_assoc] using hu P hP N hN hInj dn hdn (e (a q) * l) (t * e (b q))

variable [Finite A] [∀ w, TopologicalSpace (D.localCocycle w).Extension]
  [∀ w, IsTopologicalGroup (D.localCocycle w).Extension]
  (hOpen : ∀ᶠ w in cofinite, IsOpen (D.liftedLevel w : Set (D.localCocycle w).Extension))
  (hπ : ∀ w, IsLocalHomeomorph (projection (D.localCocycle w)))
  [IsTopologicalGroup τ.Extension] [BorelSpace τ.Extension]

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

local notation "cov" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ

include hOpen hπ in
/-- A single supercuspidal factor forces all translated radical integrals to vanish. -/
theorem HasCoverFactor.hasZeroRadicalIntegrals (he : IsHomeomorph e)
    (heq : ∀ a, projection τ (e a) = a.right) {f : E → ℂ} {u : τ.Extension → ℂ}
    (hf : HasCoverFactor D v f (u ∘ e)) (hu : IsCoverSupercuspForm τ u)
    {P : StandardParabolicFamily K (kpLinearScheme K r)}
    {s : AdelicGroupPoints.rationalSubgroup K (kpLinearScheme K r) →* E} :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ j : CoverStandardRadicalLifts P (kpCoverProjection D) s,
      IsCoverTestFunction (kpCoverProjection D) f → j.HasZeroRadicalIntegrals f := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := (cov).t2Space
  intro j ht
  apply hasZeroRadicalIntegrals_of_block (cov) j ht.1.1 ht.2.1 (v := v)
  have hsymm : IsHomeomorph e.symm := by
    have h : ⇑e.symm = ⇑(he.homeomorph e).symm := by
      funext z
      exact e.injective ((e.apply_symm_apply z).trans ((he.homeomorph e).apply_symm_apply z).symm)
    rw [h]
    exact (he.homeomorph e).symm.isHomeomorph
  have hproj : projection τ = (projection (D.localCocycle q)).comp e.symm.toMonoidHom := by
    ext1 z
    have h := heq (e.symm z)
    rw [e.apply_symm_apply] at h
    exact h
  have hproper : IsProperMap (projection τ) := by
    rw [hproj]
    change IsProperMap ((projection (D.localCocycle q)) ∘ e.symm)
    refine IsProperMap.comp ?_ hsymm.isProperMap
    refine isProperMap_groupHom_of_finiteKernel (hπ q).continuous (hπ q).isOpenMap
      (projection_surjective _) ((Set.finite_range (inl (D.localCocycle q))).subset ?_)
    exact fun z hz => ⟨_, (D.localCocycle q).inl_kernelCoefficient ⟨z, hz⟩⟩
  refine (hf.supercuspSlices D e hu).hasZeroBlockIntegrals (cov).isCoveringMap.continuous
    ((D.continuous_localEmbedding hOpen q).comp hsymm.continuous)
    ((D.localEmbedding_injective q).comp e.symm.injective) ?_ hproper ?_ ?_
  · intro x hx
    obtain ⟨z, rfl⟩ := ker_kpCoverProjection_subset_range D hx
    refine ⟨e (inl _ z), ?_⟩
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply, D.localEmbedding_inl]
  · intro z
    rw [hproj]
    let H := GeneralLinearGroupPoints.adelicHomeomorph K r
    change kpAdelicGLEval r q (H (H.symm (kpNumberFieldAdelicProjection D
      (D.localEmbedding q (e.symm z))))) = _
    rw [H.apply_symm_apply, kpAdelicGLEval_projection_localEmbedding_self]
    rfl
  · intro w hw z
    let H := GeneralLinearGroupPoints.adelicHomeomorph K r
    change kpAdelicGLEval r w (H (H.symm (kpNumberFieldAdelicProjection D
      (D.localEmbedding q (e.symm z))))) = _
    rw [H.apply_symm_apply, kpAdelicGLEval_projection_localEmbedding_of_ne D hw]

variable (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)
  {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)

include hOpen hπ hσ hν in
/-- The integrated operator of a linear combination of smooth convolution products
is trace class when each right factor has a supercusp factor at the given place. -/
theorem kpTraceSupercuspProduct_traceClass (he : IsHomeomorph e)
    (heq : ∀ a, projection τ (e a) = a.right) (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (hne : ν ≠ 0) [IsFiniteMeasure ν] :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    ∀ k ∈ Submodule.span ℂ {k : E → ℂ | ∃ (f g : E → ℂ) (u : τ.Extension → ℂ),
      IsCoverTestFunction (kpCoverProjection D) f ∧ IsCoverTestFunction (kpCoverProjection D) g ∧
      HasCoverFactor D v g (u ∘ e) ∧ IsCoverSupercuspForm τ u ∧
      k = convolutionIntegral (coverHaarMeasure cov) f g},
      ∀ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν,
        (∀ x, T x = kpTraceCoverIntegral D hOpen hπ σ hν k x) → IsTraceClass T := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨P, j, hj⟩ := exists_kpTraceCoverProduct_traceClass D hOpen hπ σ hσ hν hr hA hne
  intro k hk
  refine hj k (Submodule.span_le.mpr ?_ hk)
  rintro _ ⟨f, g, u, hf, hg, hfac, hu, rfl⟩
  exact Submodule.subset_span ⟨f, g, hf, hg,
    hfac.hasZeroRadicalIntegrals D e hOpen hπ he heq hu j hg, rfl⟩

end Langlands.KazhdanPatterson
