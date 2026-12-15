import Langlands.Covering.KazhdanPatterson.KPTraceSiegelMajorant
import Langlands.Global.AdelicNormOneSiegelRayTail

/-! # Norm density of genuine vectors on the linear quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "E" => C.datum.cocycle.Extension
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K (r+1)
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "ρ" => (𝟙 S : MatrixRepresentation S (Fin (r+1)))

private local instance : LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

local notation "σ" => kpCoverRationalLift C.datum C.rationalLift
open AdelicSubgroupPoints AdelicSiegelFactors
local notation "H" => normOneSubgroup K S
local notation "Γ" => rationalNormOneSubgroup K S
local notation "Y" => NormOneRationalQuotient K S
local notation "p₁" => kpTraceNormProjection C.datum (Nat.succ_ne_zero r)
open NormalizedTwoCocycle.Extension (inl)
open scoped ENNReal
local notation "A" => AdelicGroupPoints K S
local notation "vol" => normOneRationalQuotientHaarMeasure K S
open private genuine_closed from Langlands.Covering.KazhdanPatterson.KPDiscreteTraceSum

/-- Every vector in a genuine label space is genuine, including limits of
finite sums of irreducible vectors. -/
theorem traceLabel_genuine :
    letI := C.topology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
    (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ),
    kpLabelSpace hν C.ε.val B d t ≤ kpGenuineL2 ν hν C.ε.val := by
  let := C.topology
  intro ν hν B d t
  exact Submodule.topologicalClosure_minimal _ (sSup_le fun _ hX => hX.2.1.1) genuine_closed

theorem trace_genuine_pointwise :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), ν ≠ 0 →
    ∀ z ∈ kpGenuineL2 ν hν C.ε.val, ∀ f : Q → ℂ, Continuous f → (z : Q → ℂ) =ᵐ[ν] f →
    ∀ (x : E) (a : rootsOfUnity n K), f (q (x * inl C.datum.cocycle a)) = (C.ε.val a : ℂ) * f (q x) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro ν hν hne z hz f hf he x a
  let : ν.IsOpenPosMeasure := kpTrace_openPosMeasure C.datum C.levels C.proj C.rationalLift hν hne
  let g := inl C.datum.cocycle a
  have h : ((kpL2RightAction ν hν g z) : Q → ℂ) =ᵐ[ν] z ∘ LeftCosetSpace.rightTranslate Δ g :=
    Lp.coeFn_compMeasurePreserving z (hν g)
  rw [show kpL2RightAction ν hν g z = (C.ε.val a : ℂ) • z from hz a] at h
  have ha : f ∘ LeftCosetSpace.rightTranslate Δ g =ᵐ[ν] fun y => (C.ε.val a : ℂ) * f y := by
    filter_upwards [h, (hν g).quasiMeasurePreserving.ae_eq_comp he, he,
      Lp.coeFn_smul (C.ε.val a : ℂ) z] with y hy hy' hy'' hsm
    rw [← hy', ← hy, hsm, Pi.smul_apply, hy'', smul_eq_mul]
  exact congrFun (((hf.comp (LeftCosetSpace.continuous_rightTranslate Δ g)).ae_eq_iff_eq ν
    (continuous_const.mul hf)).mp ha) (q x)

/-- The squared norm lifted along the cover projection. -/
def traceNormDensity (f : Q → ℂ) (x : A) : ℝ :=
  ‖f (q (Function.surjInv (kpCoverProjection_surjective C.datum) x))‖ ^ 2

private theorem traceNormDensity_val (f : Q → ℂ)
    (hf : ∀ (x : E) (a : rootsOfUnity n K),
      f (q (x * inl C.datum.cocycle a)) = (C.ε.val a : ℂ) * f (q x)) (x : E) :
    C.traceNormDensity f (π x) = ‖f (q x)‖ ^ 2 := by
  let y := Function.surjInv (kpCoverProjection_surjective C.datum) (π x)
  have hy : π y = π x := Function.surjInv_eq (kpCoverProjection_surjective C.datum) _
  let a := (x⁻¹*y).left
  have he : x * inl C.datum.cocycle a = y := by
    have h : π (x⁻¹*y) = 1 := by rw [map_mul,map_inv,hy,inv_mul_cancel]
    rw [← (kpCoverProjection_eq_one_iff C.datum _).mp h,mul_inv_cancel_left]
  have ha : ‖(C.ε.val a : ℂ)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := n) _ (NeZero.ne n)
    rw [← Units.val_pow_eq_pow_val, ← map_pow, show a ^ n = 1 from Subtype.ext a.property,
      map_one,Units.val_one]
  change ‖f (q y)‖ ^ 2 = _
  rw [← he,hf,norm_mul,ha,one_mul]

private theorem traceNormDensity_invariant (f : Q → ℂ)
    (hf : ∀ (x : E) (a : rootsOfUnity n K),
      f (q (x * inl C.datum.cocycle a)) = (C.ε.val a : ℂ) * f (q x))
    (a : rationalSubgroup K S) (x : A) :
    C.traceNormDensity f (a.val*x) = C.traceNormDensity f x := by
  obtain ⟨y,rfl⟩ := kpCoverProjection_surjective C.datum x
  have ham : σ a ∈ C.rationalLift.range := by
    rw [← range_kpCoverRationalLift C.datum C.rationalLift]
    exact ⟨a,rfl⟩
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  rw [← isRationalLift_kpCoverRationalLift C.datum C.rationalLift hσ a, ← map_mul,
    C.traceNormDensity_val f hf, C.traceNormDensity_val f hf,
    LeftCosetSpace.mk_subgroup_mul Δ ⟨_, (le_sup_right : C.rationalLift.range ≤ Δ) ham⟩]

/-- The norm density of a continuous genuine representative is continuous
and has finite integral on the linear norm-one quotient. -/
theorem traceNormDensity_spec :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      ν ≠ 0 → ∀ z ∈ kpGenuineL2 ν hν C.ε.val, ∀ f : Q → ℂ, Continuous f → (z : Q → ℂ) =ᵐ[ν] f →
      (∀ x, C.traceNormDensity f (π x) = ‖f (q x)‖ ^ 2) ∧
      Continuous (C.traceNormDensity f) ∧
      (∀ a : rationalSubgroup K S, ∀ x, C.traceNormDensity f (a.val*x) = C.traceNormDensity f x) ∧
      Integrable (fun y : Y => C.traceNormDensity f (Quotient.out y : H).val) vol := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin hne z hz f hf he
  let : BorelSpace Q := ⟨rfl⟩
  have hgen := C.trace_genuine_pointwise ν hν hne z hz f hf he
  have hval := C.traceNormDensity_val f hgen
  have hi := C.traceNormDensity_invariant f hgen
  have hc : Continuous (C.traceNormDensity f) := by
    have hp := kpCoverProjection_isLocalHomeomorph C.datum C.levels C.proj
    apply (hp.isOpenMap.isQuotientMap hp.continuous (kpCoverProjection_surjective C.datum)).continuous_iff.mpr
    simp only [Function.comp_def,hval]
    exact (hf.comp (LeftCosetSpace.continuous_mk Δ)).norm.pow 2
  refine ⟨hval,hc,hi,?_⟩
  let F := fun y : H => C.traceNormDensity f y.val
  have hF (a : Γ) (y : H) : F (a.val*y) = F y := hi (rationalNormOneSubgroupInclusion K S a) y.val
  let g := LeftCosetSpace.lift Γ F hF
  have hg : Continuous g := LeftCosetSpace.continuous_lift Γ F hF (hc.comp continuous_subtype_val)
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  obtain ⟨p,hp,he',b,hb,hm⟩ := exists_kpTraceQuotientProjection C.datum C.levels C.proj C.rationalLift
    hσ (Nat.succ_ne_zero r) ν hne hν
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a => Subtype.ext a.property
  have hgp : g ∘ p = fun x => ‖f x‖ ^ 2 := by
    funext x
    obtain ⟨y,hy,rfl⟩ := kpTrace_normOne_surjective C.datum C.levels C.proj C.rationalLift
      (Nat.succ_ne_zero r) hA x
    rw [Function.comp_apply,he']
    change C.traceNormDensity f (p₁ y).val = _
    rw [kpTraceNormProjection_val C.datum _ _ hy,hval]
  have hgi : Integrable g (ν.map p) := by
    rw [integrable_map_measure hg.aestronglyMeasurable hp.aemeasurable,hgp]
    exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp ((Lp.memLp z).ae_eq he)
  rw [hm,integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr hb) ENNReal.ofReal_ne_top] at hgi
  have hfun : (fun y : Y => C.traceNormDensity f (Quotient.out y : H).val) = g := by
    funext y
    change g (LeftCosetSpace.mk Γ (Quotient.out y)) = g y
    exact congrArg g (Quotient.out_eq y)
  rw [hfun]
  exact hgi

open PositiveRealTorus

/-- Along a ray in the weak chamber with a positive simple-root logarithm,
the mass of a compact translate is little-oh of the Siegel modulus. -/
theorem traceNormDensity_rayTail :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      ν ≠ 0 → ∀ z ∈ kpGenuineL2 ν hν C.ε.val, ∀ f : Q → ℂ, Continuous f → (z : Q → ℂ) =ᵐ[ν] f →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ S)
      (nu : cocharacterLattice T) (T₀ : CommGroupScheme (Spec (CommRingCat.of K))) (j : T₀ ⟶ T)
      (hsetup : IsSiegelAlgebraicSetup K S T i nu T₀ j) (a : intrinsicSubgroup K T₀),
      (∀ l : ℕ, a ^ l ∈ weakSimpleRootChamber K T₀ T j S i nu 1) →
      (∃ α : simpleRelativeRoots i nu, 0 < characterLog K T₀.toGrp a.val (j ≫ α.val)) →
    ∀ W : Set H, IsCompact W →
      Tendsto (fun l : ℕ => (∫⁻ s in W, ENNReal.ofReal (C.traceNormDensity f
        (hsetup.positiveNormOneMap K S T i nu T₀ j (a ^ l) * s : H).val)
        ∂(Measure.haar : Measure H)) / ENNReal.ofReal (siegelModulus K S T i nu T₀ j (a ^ l)))
        atTop (𝓝 0) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin hne z hz f hf he T i nu T₀ j hsetup a ha ha' W hW
  obtain ⟨_,hc,hi,hI⟩ := C.traceNormDensity_spec ν hν hne z hz f hf he
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (S).X.left)
    infer_instance
  refine normOneSiegelRayTail ρ hsetup (isConnectedReductive_generalLinear K (Fin (r+1)))
    (Nat.succ_pos _) hρ a ha ha' (fun x : H => ENNReal.ofReal (C.traceNormDensity f x.val))
    (ENNReal.measurable_ofReal.comp (hc.comp continuous_subtype_val).measurable) ?_ ?_ W hW
  · exact fun y hy x => congrArg ENNReal.ofReal (hi (rationalNormOneSubgroupInclusion K S ⟨y,hy⟩) x.val)
  · exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp hI.2

end Langlands.KazhdanPatterson.KPTraceCoverData
