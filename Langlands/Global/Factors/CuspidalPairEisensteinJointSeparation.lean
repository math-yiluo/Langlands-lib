import Langlands.Global.Factors.CuspidalPairEisensteinJointSections

/-! # Joint local sections from a separation of finite slices -/

noncomputable section

universe u w

open scoped TensorProduct Manifold ContDiff Classical Matrix.Norms.Operator

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Automorphic InfinitePlaceFamily NumberField Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean ArchimedeanGL
open AdelicBlockParabolic Oneplace ArchimedeanSection

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}
variable [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {φ : AdelicGL F (r + t + 2) → ℂ}

section Slices

open private Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace
  from Langlands.Global.Factors.CuspidalPairEisensteinPadicLocalSlice

open Shahidi Semilocal

attribute [local instance] Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctions
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicForms
  Oneplace.instAddCommGroupSubtypeForallAdelicGLComplexMemSubmoduleRationalInvariantFunctionsContinuousRationalFunctionsFiniteSmoothRationalFunctionsAutomorphicFormsSpace

attribute [local instance] leviCoefficientsAddCommGroup jointFiniteGroup

set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency true

variable {π : ∀ i : Index F, Blocks (placeField i) (blockShape r t)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] (dualRealization T').placeDensityModels.subspace i)

set_option maxHeartbeats 4000000 in
/-- Assemble the joint expansion from semilocal expansions for any pair of finite
slices. The complementary space `W` can also contain multiplicities. -/
theorem jointLocalSections_of_separation (D : CuspidalSpectralPresentation.{u, w} T)
    (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T')) (S : Finset (FinitePlace F))
    (hφ : IsSection T T' φ)
    (A₀ : T.FiniteSlice) (A₁ : (dualRealization T').FiniteSlice)
    (hspan : HasFiniteSliceSpan A₀.subspace A₁.subspace φ)
    (he₀ : ∀ i, IsBlockModel T.placeDensityModels i (π i (0 : Fin 2)) (e₀ i))
    (he₁ : ∀ i, IsBlockModel (dualRealization T').placeDensityModels i (π i (1 : Fin 2)) (e₁ i))
    (s : ℂ) {h : AdelicGL F (r + t + 2)} (hhS : ∀ v ∈ S, comp F (r + t + 2) v h = 1)
    (hhinf : AdelicGL.infinite F (r + t + 2) h = 1)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (sep : (⨂[ℂ] v : S, PairSpace D Dd v.1) ⊗[ℂ] W ≃ₗ[ℂ]
      ⨂[ℂ] i, pairCarrier A₀.subspace.Space A₁.subspace.Space i)
    (hexpand : ∀ k₀ : PrimitiveAdelicHeight.standardCompact F (r + t + 2),
      (∀ v ∈ S, comp F (r + t + 2) v k₀.val = 1) →
      ∃ (d : ℕ) (f : Fin d → ∀ v : S, PadicSourceSpace D Dd v.1 s) (q : Fin d → W), ∀ y,
        sep.symm (normalizedSemilocalSlice S hφ hspan s k₀ y) =
          ∑ k, PiTensorProduct.tprod ℂ (fun v : S =>
            (CompletionPadic.padicField v.1).canonicalTopologicalData.shahidiSourceEval
              (Nat.succ_pos r) (Nat.succ_pos t) s (SmoothRep.representation (D.localFactor v.1))
              (SmoothRep.representation (Dd.localFactor v.1)) (f k v) (y v)) ⊗ₜ[ℂ] q k) :
    JointLocalSectionsStatement e₀ e₁ D Dd S φ s h := by
  classical
  obtain ⟨p₀, k₀, -, hk₀S, hpk⟩ := exists_parabolic_compact_away_finset S h hhS
  obtain ⟨q, k', hk'K, hqk, hqinf, hk'inf, hk'fin, hlevi₀⟩ :=
    exists_parabolic_factor_finite p₀ k₀.2 ((congrArg _ hpk).trans hhinf)
  obtain ⟨e, hlevi⟩ : ∃ e : FiniteLevi F (blockShape r t),
      (blockShape r t).leviProjection (Adeles F) q =
        AdelicBlockParabolic.leviPair F (blockShape r t) 1 e := ⟨_, hlevi₀⟩
  have hk'S : ∀ v ∈ S, comp F (r + t + 2) v k' = 1 := fun v hv =>
    (congrArg (FiniteAdelicGL.localProjection F (r + t + 2) v) hk'fin).trans (hk₀S v hv)
  have hqS : ∀ v ∈ S, comp F (r + t + 2) v q.val = 1 := fun v hv => by
    have h1 : comp F (r + t + 2) v (q.val * k') = 1 :=
      (congrArg _ (hqk.trans hpk)).trans (hhS v hv)
    rwa [map_mul, hk'S v hv, mul_one] at h1
  obtain ⟨n, κ, c, hκ, hexp, hsmooth, hfin⟩ := exists_jointUnitary_expansion hφ
  have hkaK : ∀ a, k' * jointInclusion (r + t + 2) (κ a) ∈
      PrimitiveAdelicHeight.standardCompact F (r + t + 2) :=
    fun a => mul_mem hk'K (jointInclusion_mem_standardCompact _ (hκ a))
  have hkaS : ∀ a, ∀ v ∈ S, comp F (r + t + 2) v (k' * jointInclusion (r + t + 2) (κ a)) = 1 :=
    fun a v hv => by
      rw [map_mul, hk'S v hv, one_mul]
      exact (congrArg (FiniteAdelicGL.localProjection F (r + t + 2) v)
        (finite_jointInclusion _ (κ a))).trans (map_one _)
  choose m fs qq hsec using fun a =>
    hexpand ⟨_, hkaK a⟩ (hkaS a)
  obtain ⟨V, hVfin, hVst, hV⟩ :=
    exists_compactSlice_support (π := π) e₀ e₁ hφ A₀ A₁ s
  have : ∀ i, FiniteDimensional ℂ (V i) := hVfin
  let M := ⨂[ℂ] v : S, PairSpace D Dd v.1
  let U : (∀ v : S, FiniteLocalGL F (r + 1 + (t + 1)) v.1) → (Σ a : Fin n, Fin (m a)) → M :=
    fun y b => PiTensorProduct.tprod ℂ fun v =>
      (CompletionPadic.padicField v.1).canonicalTopologicalData.shahidiSourceEval
        (Nat.succ_pos r) (Nat.succ_pos t) s (SmoothRep.representation (D.localFactor v.1))
        (SmoothRep.representation (Dd.localFactor v.1)) (fs b.1 b.2 v) (y v)
  let Zmap : Fin n → ((Σ a : Fin n, Fin (m a)) → M) →ₗ[ℂ]
      ⨂[ℂ] i, pairCarrier A₀.subspace.Space A₁.subspace.Space i :=
    fun a => ∑ l : Fin (m a), sep.toLinearMap ∘ₗ (TensorProduct.mk ℂ M _).flip (qq a l) ∘ₗ
      LinearMap.proj (⟨a, l⟩ : Σ a : Fin n, Fin (m a))
  let ce := levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e)
  let Γ : (⨂[ℂ] i, pairCarrier A₀.subspace.Space A₁.subspace.Space i) →ₗ[ℂ]
      JointCoefficients (PairFinite T (dualRealization T')) π :=
    (pairDecomposition e₀ e₁).toLinearMap ∘ₗ sliceTensorLift A₀ A₁ ∘ₗ
      (ce • sliceTranslate A₀.subspace A₁.subspace e)
  let L : Fin n → ((Σ a : Fin n, Fin (m a)) → M) →ₗ[ℂ]
      JointCoefficients (PairFinite T (dualRealization T')) π := fun a => Γ ∘ₗ Zmap a
  have hZ : ∀ a y, Zmap a (U y) = (semilocalTwist (r := r) (t := t) S s y)⁻¹ •
      semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y := fun a y => by
    have h1 : sep (sep.symm (normalizedSemilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y)) =
        (semilocalTwist (r := r) (t := t) S s y)⁻¹ • semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y :=
      sep.apply_symm_apply _
    refine Eq.trans ?_ h1
    refine (LinearMap.sum_apply _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg sep (hsec a y)).symm
    exact (map_sum sep _ _).symm
  have hsl : ∀ a y, semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y =
      semilocalTwist (r := r) (t := t) S s y • Zmap a (U y) := fun a y => by
    refine Eq.trans ?_ (congrArg (semilocalTwist (r := r) (t := t) S s y • ·) (hZ a y)).symm
    exact (((smul_smul _ _ _).trans (congrArg (· • _)
      (mul_inv_cancel₀ (semilocalTwist_ne_zero (r := r) (t := t) S s y)))).trans
        (one_smul _ _)).symm
  have hmem : ∀ a y, L a (U y) ∈ LinearMap.range (LinearMap.lTensor
      (PairFinite T (dualRealization T')) (PiTensorProduct.map fun i => (V i).subtype)) :=
    fun a y => by
      have hz : RepresentsSlice A₀.subspace A₁.subspace φ s
          (blockSemilocal r t S y * k' * jointInclusion (r + t + 2) (κ a))
          (semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y) :=
        (semilocalSlice_spec S hφ hspan s ⟨_, hkaK a⟩ y).congr_point (mul_assoc _ _ _).symm
      have hx : AdelicGL.infinite F (r + t + 2) (blockSemilocal r t S y * k') = 1 := by
        rw [map_mul, hk'inf, mul_one]
        exact infinite_semilocalAt _ _ _
      have h0 := pairDecomposition_translate_mem e₀ e₁ hV hφ hspan hx (κ a) (hκ a) hz
        (e (0 : Fin 2)) (e (1 : Fin 2))
      have hL : L a (U y) = (semilocalTwist (r := r) (t := t) S s y)⁻¹ • (ce •
          pairDecomposition e₀ e₁ (TensorProduct.map
            (T.realization.finiteRepresentation (e (0 : Fin 2)))
            ((dualRealization T').realization.finiteRepresentation (e (1 : Fin 2)))
            (sliceTensorLift A₀ A₁
              (semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y)))) :=
        (congrArg Γ (hZ a y)).trans ((map_smul Γ _ _).trans (congrArg (_ • ·)
          (pairDecomposition_sliceTranslate e₀ e₁ _ _ ce e _)))
      exact LinearMap.mem_range.mpr ((LinearMap.mem_range.mp
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ ce h0))).imp fun w hw => hw.trans hL.symm)
  let G : (∀ v : S, FiniteLocalGL F (r + 1 + (t + 1)) v.1) →
      (∀ i : Index F, Langlands.GeneralLinear (r + t + 2) (placeField i)) → ℂ := fun y g =>
    (semilocalTwist (r := r) (t := t) S s y)⁻¹ *
      twisted (r := r) (t := t) φ s (blockSemilocal r t S y * jointInclusion (r + t + 2) g * h)
  have hG : ∀ y (p : ∀ i : Index F, (blockShape r t).parabolic (placeField i))
      (k : ∀ i : Index F, unitaryCompact (placeField i) (r + t + 2)),
      G y (fun i => (p i : Langlands.GeneralLinear (r + t + 2) (placeField i)) * k i) =
        (∏ i, inducingCharacter (blockShape r t) (placeParameter r t s)
          ((blockShape r t).leviProjection (placeField i) (p i))) *
          ∑ a, c a (fun i => k i) * cuspidalJointRealization e₀ e₁ (L a (U y))
            (fun i => (blockShape r t).leviProjection (placeField i) (p i)) := fun y p k => by
    have hcore := twisted_semilocal_jointInclusion e₀ e₁ hφ hspan S s hκ hexp hk'K hqinf hk'inf
      hqS e hlevi y p k
    have hΓ' : ∀ a, pairDecomposition e₀ e₁ (sliceTensorLift A₀ A₁
        (levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) •
          sliceTranslate A₀.subspace A₁.subspace e
            (semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y))) =
        semilocalTwist (r := r) (t := t) S s y • L a (U y) := fun a =>
      (congrArg Γ (hsl a y)).trans (map_smul Γ _ _)
    have hΓ : ∀ a, cuspidalJointRealization e₀ e₁ (pairDecomposition e₀ e₁
        (sliceTensorLift A₀ A₁
          (levFactor s (AdelicBlockParabolic.leviPair F (blockShape r t) 1 e) •
            sliceTranslate A₀.subspace A₁.subspace e
              (semilocalSlice S hφ hspan s ⟨_, hkaK a⟩ y))))
        (fun i => (blockShape r t).leviProjection (placeField i) (p i)) =
        semilocalTwist (r := r) (t := t) S s y * cuspidalJointRealization e₀ e₁ (L a (U y))
          (fun i => (blockShape r t).leviProjection (placeField i) (p i)) := fun a =>
      (congrArg (fun w => cuspidalJointRealization e₀ e₁ w
          (fun i => (blockShape r t).leviProjection (placeField i) (p i))) (hΓ' a)).trans
        (congrArg (fun f => f (fun i => (blockShape r t).leviProjection (placeField i) (p i)))
          (map_smul (cuspidalJointRealization e₀ e₁) _ _))
    refine (congrArg (fun x => (semilocalTwist (r := r) (t := t) S s y)⁻¹ *
      twisted (r := r) (t := t) φ s (blockSemilocal r t S y * jointInclusion (r + t + 2)
        (fun i => (p i : Langlands.GeneralLinear (r + t + 2) (placeField i)) * k i) * x))
      (hqk.trans hpk).symm).trans ?_
    refine (congrArg (_ * ·) hcore).trans ?_
    refine Eq.trans ?_ (inv_mul_mul_sum_mul Finset.univ
      (semilocalTwist_ne_zero (r := r) (t := t) S s y) _ _ _)
    exact congrArg (fun z => (semilocalTwist (r := r) (t := t) S s y)⁻¹ *
      ((∏ i, inducingCharacter (blockShape r t) (placeParameter r t s)
        ((blockShape r t).leviProjection (placeField i) (p i))) * z))
      (Finset.sum_congr rfl fun a _ => congrArg (c a (fun i => k i) * ·) (hΓ a))
  obtain ⟨d, Λ₁, f, hf⟩ := exists_jointTransport_expansion_of_family
    (isJointRealization_cuspidalJoint e₀ e₁ he₀ he₁) (placeCompactFactor (r + t + 2))
    (fun _ => placeParameter r t s) V hVst c hsmooth hfin L U hmem G hG
  obtain ⟨d', bi, Λ, f', hf'⟩ := exists_jointTransport_entries (fun _ => placeParameter r t s)
    (cuspidalJointRealization e₀ e₁) Λ₁ f
  unfold JointLocalSectionsStatement
  refine ⟨d', fun j => fs (bi j).1 (bi j).2, Λ, f', fun y g => ?_⟩
  exact (mul_inv_cancel_left₀ (semilocalTwist_ne_zero (r := r) (t := t) S s y) _).symm.trans
    (congrArg (semilocalTwist (r := r) (t := t) S s y * ·) ((hf y g).trans (hf' (U y) g)))

end Slices

end Langlands.Global.CuspidalPairEisenstein
