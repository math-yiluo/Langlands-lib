import Langlands.Covering.KazhdanPatterson.KPCompactFibreLevel

/-! # Tests on a family of commuting actions at a fixed level -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory Filter
open scoped InnerProductSpace Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals Langlands.Analysis
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Archimedean
open Langlands.TraceFormula Langlands.TraceFormula.RestrictedTensor Langlands.TraceFormula.ArchimedeanUnitary

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL K n)] [BorelSpace (InfiniteAdelicGL K n)]
  {D : Type*} [Group D] [TopologicalSpace D]

/-- A commuting pair of actions with rapid smoothing at one finite level. -/
structure KPRapidLevelAction (m : Measure (InfiniteAdelicGL K n)) [m.IsHaarMeasure]
    (U : Subgroup D) (E H : Type*) [NormedAddCommGroup E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  π : E → InfiniteAdelicGL K n →* H →L[ℂ] H
  unitary : ∀ x, IsUnitaryRepresentation (π x)
  τ : E → D →* H →L[ℂ] H
  isometry : ∀ x d z, ‖τ x d z‖ = ‖z‖
  joint : Continuous fun p : (E × D) × H => τ p.1.1 p.1.2 p.2
  comm : ∀ x g d, π x g ∘L τ x d = τ x d ∘L π x g
  rapid : IsKPRapidAtLevel m π unitary τ U

namespace KPRapidLevelAction
variable {m : Measure (InfiniteAdelicGL K n)} [m.IsHaarMeasure] {U : Subgroup D}
  {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : KPRapidLevelAction m U E H)

/-- Restriction to an injectively parametrized affine subspace, including a
fixed-centre slice of imaginary twists. -/
def affine [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] E) (hL : Function.Injective L) (a : E) : KPRapidLevelAction m U V H where
  π x := R.π (a + L x)
  unitary _ := R.unitary _
  τ x := R.τ (a + L x)
  isometry _ := R.isometry _
  joint := R.joint.comp (((continuous_const.add (L.continuous_of_finiteDimensional.comp
    continuous_fst.fst)).prodMk continuous_fst.snd).prodMk continuous_snd)
  comm _ := R.comm _
  rapid := R.rapid.comp_affine L hL a

variable [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  (η : Measure D) (f : D → ℂ) (hf : Integrable f η) (a : SmoothCompactKernel K n)

private theorem orbit (x : E) (z : H) : AEStronglyMeasurable (fun d => R.τ x d z) η :=
  (R.joint.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)).aestronglyMeasurable

/-- The archimedean smoothing operator following integration at the finite places. -/
def test (x : E) : H →L[ℂ] H :=
  kpSmoothedKernel m R.π R.unitary (fun t => integratedIsometricAction η (R.τ t)
    (R.isometry t) (R.orbit η t) f hf) a x

variable [MeasurableMul D] [η.IsMulLeftInvariant]

/-- Left invariance at a single element suffices for a fixed image. -/
theorem test_fixed (x : E) (d : D) (hd : ∀ g, f (d * g) = f g) (z : H) :
    R.τ x d (R.test η f hf a x z) = R.test η f hf a x z := by
  let w := integratedIsometricAction η (R.τ x) (R.isometry x) (R.orbit η x) f hf z
  have hw : R.τ x d w = w := integratedIsometricAction_leftFixed η _ _ _ f hf d hd z
  change R.τ x d (integratedKernel m (R.π x) (R.unitary x) a w) = _
  let : SecondCountableTopology (InfiniteAdelicGL K n) := infiniteGL_secondCountableTopology K n
  have hn (g) (v : H) : ‖R.π x g v‖ = ‖v‖ :=
    (LinearMap.norm_map_iff_inner_map_map (R.π x g)).mpr ((R.unitary x).2 g) v
  have hm (v : H) : AEStronglyMeasurable (fun g => R.π x g v) m :=
    ((R.unitary x).1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have ha : Integrable a.val.val m :=
    (ArchimedeanGL.continuous K n a.val).integrable_of_hasCompactSupport a.property
  change R.τ x d (∫ g, a.val.val g • R.π x g w ∂m) = ∫ g, a.val.val g • R.π x g w ∂m
  rw [← (R.τ x d).integral_comp_comm (isometricActionIntegrand_integrable m _ hn hm _ ha w)]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [map_smul, ← ContinuousLinearMap.comp_apply, ← R.comm]
  rw [ContinuousLinearMap.comp_apply, hw]

/-- A local action intertwined by the subspace inclusion also fixes the image
of the compressed test. -/
theorem compression_fixed (x : E) (S : Submodule ℂ H) [CompleteSpace S]
    {G : Type*} [Group G] (j : G →* D) (ρ : Representation ℂ G S)
    (hρ : ∀ g (z : S), (ρ g z).val = R.τ x (j g) z.val)
    (g : G) (hg : ∀ d, f (j g * d) = f d) (z : S) :
    ρ g (orthogonalCompression S (R.test η f hf a x) z) =
      orthogonalCompression S (R.test η f hf a x) z := by
  have hpres (k : G) (w : H) (hw : w ∈ S) : R.τ x (j k) w ∈ S :=
    (hρ k ⟨w,hw⟩) ▸ (ρ k ⟨w,hw⟩).property
  have h := comp_starProjection_of_adjoint S (R.τ x (j g)) (R.τ x (j g)⁻¹)
    (inner_act_left (R.isometry x) (j g)) (hpres g) (by rw [← map_inv]; exact hpres _)
  apply Subtype.ext
  rw [hρ]
  change R.τ x (j g) (S.starProjection (R.test η f hf a x z.val)) = _
  rw [← ContinuousLinearMap.comp_apply,h,ContinuousLinearMap.comp_apply,R.test_fixed η f hf a x _ hg]
  rfl

/-- Summability over the orthogonal labels and the Euclidean parameter for
weakly measurable left factors of uniformly polynomial growth. -/
theorem traceSummable [SFinite η] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hu : ∀ u : U, ∀ d, f (u.val * d) = f d)
    {J : Type*} (W : J → Submodule ℂ H) [∀ i, CompleteSpace (W i)]
    [∀ i, TopologicalSpace.SeparableSpace (W i)] (ho : Pairwise fun i j => W i ⟂ W j)
    (B : ∀ i, E → W i →L[ℂ] W i)
    (hm : ∀ i y z, AEStronglyMeasurable (fun x => ⟪y,B i x z⟫_ℂ) μ)
    (b p : ℝ) (hb : 0 ≤ b) (hB : ∀ i, ∀ᵐ x ∂μ, ‖B i x‖ ≤ b * (1 + ‖x‖) ^ p) :
    KPTraceSummable (J := J) (E := fun _ => E) (H := fun i => W i) (fun _ => μ)
      (fun i x => B i x ∘L orthogonalCompression (W i) (R.test η f hf a x)) := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((Module.finrank ℝ E : ℝ) + p)
  have hj (z : H) : AEStronglyMeasurable (fun t : E × D => R.τ t.1 t.2 z) (μ.prod η) :=
    (R.joint.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  refine KPTraceSummable.of_finite_level μ W ho B hm _ (Eventually.of_forall fun x => by positivity)
    hB q ?_ m R.π R.unitary η R.τ R.isometry (R.orbit η) hj U (fun x g u => R.comm x g u)
    R.rapid f hf hu a
  have h : (Module.finrank ℝ E : ℝ) < q - p := lt_sub_iff_add_lt.mpr hq
  refine ((integrable_one_add_norm (μ := μ) h).const_mul b).congr (Eventually.of_forall fun x => ?_)
  simp only [mul_assoc, ← Real.rpow_add (by positivity : 0 < 1 + ‖x‖)]
  ring_nf

end KPRapidLevelAction

open Langlands.GeneralLinear
section Compact
open NumberField
open scoped Classical NNReal
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [NumberField k] {r : ℕ} (B : BlockShape r)
  [MeasurableSpace (InfiniteAdelicGL k r)] [BorelSpace (InfiniteAdelicGL k r)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [SecondCountableTopology D]
  (ν : Measure (standardInfiniteCompact k r)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (ρ : B.parabolic (InfiniteAdeles k) →* F →L[ℂ] F)
  (σ : (Fin B.length → ℝ) → D →* F →L[ℂ] F)
  (hc : ∀ a p d, ρ p ∘L σ a d = σ a d ∘L ρ p)
  (hn : ∀ p w, ‖ρ p w‖ = ‖w‖) (ht : Continuous fun x : B.parabolic (InfiniteAdeles k) × F => ρ x.1 x.2)
  (hs : ∀ t, ρ (kpInfiniteBlockSection k B t) = 1)
  (hi : ∀ a d z, ‖σ a d z‖ = ‖z‖)
  (hj : Continuous fun x : ((Fin B.length → ℝ) × D) × F => σ x.1.1 x.1.2 x.2)
  (U : Subgroup D) (hu : ∀ a (u : U), σ a u = σ 0 u)

local notation "S" => MonoidHom.comp (σ 0) (Subgroup.subtype U)
local notation "H" => kpCompactBlockSpace k B ν ρ
local notation "P" => kpLevelFibreAction k B ρ σ hc U
local notation "Y" => MonoidHom.ker (kpInfiniteBlockHeight k B)

include hn ht hs hi hj hu in
/-- Produce a family for testing from the compact fibre data, retaining the
identification of the finite action and the normalized orbit formula. -/
theorem exists_kpRapidLevelAction (m : Measure (InfiniteAdelicGL k r)) [m.IsHaarMeasure]
    (hf : FiniteDimensional ℂ (fixedSubspace S) ∨ ∀ η : Measure Y, η.IsHaarMeasure →
      IsKPFibreSmoothing η (kpInductionFibreCoordinates (kpInfiniteBlockKernel k B)) (fun z => P z.val)) :
    ∃ R : KPRapidLevelAction m U (Fin B.length → ℝ) H,
      R.τ = kpCompactFiniteAction k B ν ρ σ hc ∧
      HasKPNormalizedBlockOrbits k B ν P R.π R.τ U (fixedFibreProjection S ν H) := by
  have hU (z : F) : Continuous fun u : U => σ 0 u z :=
    hj.comp ((continuous_const.prodMk continuous_subtype_val).prodMk continuous_const)
  obtain ⟨π,hπ,hcomm,ho,hr⟩ := exists_kpRapidFibreLevel k B ν ρ σ hc hn ht hs hi U hu m hU hf
  exact ⟨⟨π,hπ,_,kpCompactFiniteAction_norm k B ν ρ σ hc hi,
    continuous_kpCompactFiniteAction k B ν ρ σ hc hi hj,hcomm,hr⟩,rfl,ho⟩

end Compact
end Langlands.KazhdanPatterson
