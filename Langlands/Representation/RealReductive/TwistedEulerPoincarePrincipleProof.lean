import Langlands.LinearAlgebra.HopfTraceProof
import Langlands.Representation.Archimedean.RelativeCohomologyEuler
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Langlands.Representation.RealReductive.EulerPoincareCochainTrace
import Langlands.Representation.RealReductive.MatrixInvolutionTwistCompatibilityProof
import Langlands.Representation.RealReductive.TwistedEulerPoincarePrincipleStatement
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule

/-!
# The twisted Euler–Poincaré principle

Differentiation gives the twisted action on Harish-Chandra vectors.
Pullback on the Lie arguments and postcomposition on the coefficients give
a relative cochain endomorphism. The Hopf trace formula identifies its
alternating trace with the Lefschetz number on relative cohomology.
-/

noncomputable section

open Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

section RelativeComplex

variable {K L E : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup E] [Module ℂ E]
  (P : HarishChandraPair K L) (ρ : Representation ℂ K E) (π : L →ₗ⁅ℂ⁆ Module.End ℂ E)
  (θK : K →* K) (D : L →ₗ⁅ℂ⁆ L) (A : Module.End ℂ E)
  (hD : ∀ X ∈ P.kAlgebra, D X ∈ P.kAlgebra)
  (had : ∀ k X, D (P.ad k X) = P.ad (θK k) (D X))
  (hK : ∀ k x, A (ρ (θK k) x) = ρ k (A x))
  (hL : ∀ X x, A (π (D X) x) = π X (A x))

private def twistCoefficient :
    HarishChandraPair.coefficientIntertwiners (ρ.comp θK) (π.comp D) ρ π :=
  ⟨A, HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨hK, hL⟩⟩

private def twistCochain (θK : K →* K) (D : L →ₗ⁅ℂ⁆ L) (A : Module.End ℂ E)
    (hD : ∀ X ∈ P.kAlgebra, D X ∈ P.kAlgebra)
    (had : ∀ k X, D (P.ad k X) = P.ad (θK k) (D X))
    (hK : ∀ k x, A (ρ (θK k) x) = ρ k (A x))
    (hL : ∀ X x, A (π (D X) x) = π X (A x))
    (q : ℕ) : Module.End ℂ (P.cochains ρ π q) where
  toFun c := ⟨A.compAlternatingMap (c.val.compLinearMap D.toLinearMap), by
    refine P.compAlternatingMap_mem_cochains (twistCoefficient ρ π θK D A hK hL) q ?_
    refine ⟨⟨fun x i hi => c.property.1.1 _ i (hD _ hi), ?_⟩, ?_⟩
    · intro y hy x
      change π (D y) (c.val (fun i => D (x i))) =
        ∑ i, c.val (fun j => D (Function.update x i ⁅y, x i⁆ j))
      rw [c.property.1.2 (D y) (hD y hy)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← D.map_lie]
      exact congrArg c.val (Function.comp_update D x i ⁅y, x i⁆).symm
    · intro k x
      change c.val (fun i => D (P.ad k (x i))) = ρ (θK k) (c.val (fun i => D (x i)))
      simp only [had]
      exact c.property.2 (θK k) _⟩
  map_add' c c' := Subtype.ext (AlternatingMap.ext fun x => by
    change A (c.val (fun i => D (x i)) + c'.val (fun i => D (x i))) =
      A (c.val (fun i => D (x i))) + A (c'.val (fun i => D (x i)))
    exact map_add A _ _)
  map_smul' a c := Subtype.ext (AlternatingMap.ext fun x => by
    change A (a • c.val (fun i => D (x i))) = a • A (c.val (fun i => D (x i)))
    exact map_smul A a _)

include hD had hK hL in
private theorem twistCochain_differential (q : ℕ) (c : P.cochains ρ π q) (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential π q (twistCochain P ρ π θK D A hD had hK hL q c).val x =
      A (chevalleyEilenbergDifferential π q c.val (fun i => D (x i))) := by
  change chevalleyEilenbergDifferential π q
    ((twistCoefficient ρ π θK D A hK hL).val.compAlternatingMap
      (c.val.compLinearMap D.toLinearMap)) x = _
  let f := twistCoefficient ρ π θK D A hK hL
  rw [HarishChandraPair.chevalleyEilenbergDifferential_compAlternatingMap f q
    (c.val.compLinearMap D.toLinearMap) x]
  change A (chevalleyEilenbergDifferential (π.comp D) q
    (c.val.compLinearMap D.toLinearMap) x) = _
  apply congrArg A
  simp only [chevalleyEilenbergDifferential_apply, AlternatingMap.compLinearMap_apply,
    LieHom.coe_toLinearMap, LieHom.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← D.map_lie]
  exact congrArg (fun y => (-1 : ℤ) ^ (j : ℕ) • c.val y)
    (Function.comp_update D (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆)

include hD had hK hL in
private theorem hopfTrace_twist
    (hcov : ∀ (k : K) (X : L) (x : E), ρ k (π X x) = π (P.ad k X) (ρ k x))
    (hFin : ∀ q, FiniteDimensional ℂ (P.cochains ρ π q))
    (N : ℕ) (htop : Subsingleton (P.cochains ρ π (N + 1))) :
    ∃ U : ∀ q, Module.End ℂ (P.cohomology ρ π q),
      (∀ q (c c' : P.cocycles ρ π q),
        c'.val = A.compAlternatingMap (c.val.compLinearMap D.toLinearMap) →
        U q (Submodule.Quotient.mk c) = Submodule.Quotient.mk c') ∧
      (∑ q ∈ Finset.range (N + 1), (-1 : ℂ) ^ q *
        LinearMap.trace ℂ _ (twistCochain P ρ π θK D A hD had hK hL q)) =
        ∑ q ∈ Finset.range (N + 1), (-1 : ℂ) ^ q * LinearMap.trace ℂ _ (U q) := by
  let (q : ℕ) : AddCommGroup (L [⋀^Fin q]→ₗ[ℂ] E) := AlternatingMap.instAddCommGroup
  let C (q : ℕ) := P.cochains ρ π q
  let (q : ℕ) : AddCommGroup (C q) := Submodule.addCommGroup (C q)
  let (q : ℕ) : AddCommGroup (P.cocycles ρ π q) := Submodule.addCommGroup (P.cocycles ρ π q)
  let Z (q : ℕ) := (P.cocycles ρ π q).comap (C q).subtype
  let (q : ℕ) : AddCommGroup (Z q) := Submodule.addCommGroup (Z q)
  let eZ (q : ℕ) : Z q ≃ₗ[ℂ] P.cocycles ρ π q :=
    Submodule.comapSubtypeEquivOfLe inf_le_left
  let B (q : ℕ) := (P.coboundaries ρ π q).comap (eZ q).toLinearMap
  let T (q : ℕ) := twistCochain P ρ π θK D A hD had hK hL q
  let dC (q : ℕ) := P.differentialToCocycles ρ π hcov q
  have hdB (q : ℕ) (c : C q) : dC q c ∈ P.coboundaries ρ π (q + 1) :=
    ⟨c.val, c.property, (coe_chevalleyEilenbergAlternating π q c.val).symm⟩
  let d (q : ℕ) : C q →ₗ[ℂ] B (q + 1) :=
    ((eZ (q + 1)).symm.toLinearMap.comp (dC q)).codRestrict _ (fun c => by
      change eZ (q + 1) ((eZ (q + 1)).symm (dC q c)) ∈ P.coboundaries ρ π (q + 1)
      rw [LinearEquiv.apply_symm_apply]
      exact hdB q c)
  have hdSurj (q : ℕ) : Function.Surjective (d q) := by
    intro b
    obtain ⟨c, hc, he⟩ := b.property
    refine ⟨⟨c, hc⟩, Subtype.ext ((eZ (q + 1)).injective ?_)⟩
    change eZ (q + 1) ((eZ (q + 1)).symm (dC q ⟨c, hc⟩)) = eZ (q + 1) b.val
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (AlternatingMap.ext fun x => (chevalleyEilenbergD_apply π q c x).trans
      (congrFun he x))
  have hdKer (q : ℕ) : LinearMap.ker (d q) = Z q := by
    ext c
    rw [LinearMap.mem_ker]
    constructor
    · intro hc
      have h := congrArg (fun b : B (q + 1) => eZ (q + 1) b.val) hc
      change eZ (q + 1) ((eZ (q + 1)).symm (dC q c)) = eZ (q + 1) 0 at h
      rw [LinearEquiv.apply_symm_apply, (eZ (q + 1)).map_zero] at h
      refine ⟨c.property, LinearMap.mem_ker.mpr ?_⟩
      have hz := congrArg Subtype.val h
      exact (coe_chevalleyEilenbergAlternating π q c.val).symm.trans
        (congrArg (fun z : L [⋀^Fin (q + 1)]→ₗ[ℂ] E => ⇑z) hz)
    · intro hc
      apply Subtype.ext
      change (eZ (q + 1)).symm (dC q c) = 0
      rw [← (eZ (q + 1)).symm.map_zero]
      apply congrArg (eZ (q + 1)).symm
      apply Subtype.ext
      exact AlternatingMap.ext fun x => (chevalleyEilenbergD_apply π q c.val x).trans
        (congrFun (LinearMap.mem_ker.mp hc.2) x)
  have hZ (q : ℕ) : Set.MapsTo (T q) (Z q) (Z q) := by
    intro c hc
    refine ⟨(T q c).property, LinearMap.mem_ker.mpr ?_⟩
    funext x
    change chevalleyEilenbergDifferential π q (T q c).val x = 0
    have hc' : chevalleyEilenbergDifferential π q c.val = 0 := LinearMap.mem_ker.mp hc.2
    rw [twistCochain_differential, hc', Pi.zero_apply, map_zero]
  let TZ (q : ℕ) := (T q).restrict (hZ q)
  have hdZ (q : ℕ) (c : C q) : (d q (T q c)).val = TZ (q + 1) (d q c).val := by
    apply Subtype.ext
    apply Subtype.ext
    apply AlternatingMap.ext
    intro x
    change chevalleyEilenbergD π q (T q c).val x =
      A (chevalleyEilenbergD π q c.val (fun i => D (x i)))
    simp only [chevalleyEilenbergD_apply]
    exact twistCochain_differential P ρ π θK D A hD had hK hL q c x
  have hB (q : ℕ) : Set.MapsTo (TZ q) (B q) (B q) := by
    intro z hz
    cases q with
    | zero =>
      have he : eZ 0 z = 0 := (Submodule.mem_bot ℂ).mp hz
      have hz' : z = 0 := (eZ 0).injective (he.trans (eZ 0).map_zero.symm)
      rw [hz', (TZ 0).map_zero]
      exact Submodule.zero_mem _
    | succ q =>
      obtain ⟨c, hc⟩ := hdSurj q ⟨z, hz⟩
      have hcz : (d q c).val = z := congrArg Subtype.val hc
      rw [← hcz, ← hdZ]
      exact (d q (T q c)).property
  have hdComm (q : ℕ) : (d q).comp (T q) = ((TZ (q + 1)).restrict (hB (q + 1))).comp (d q) :=
    LinearMap.ext fun c => Subtype.ext (hdZ q c)
  have hzero : Subsingleton (B 0) := by
    refine ⟨fun b b' => Subtype.ext ((eZ 0).injective ?_)⟩
    exact ((Submodule.mem_bot ℂ).mp b.property).trans ((Submodule.mem_bot ℂ).mp b'.property).symm
  let := htop
  have htopB : Subsingleton (B (N + 1)) := inferInstance
  let (q : ℕ) : FiniteDimensional ℂ (C q) := hFin q
  have hopf := Langlands.LinearAlgebra.hopfTrace Z B T hZ hB d hdSurj hdKer hdComm N hzero htopB
  let projection (q : ℕ) : Z q →ₗ[ℂ] P.cohomology ρ π q :=
    (P.coboundaries ρ π q).mkQ.comp (eZ q).toLinearMap
  have hprojection (q : ℕ) : Function.Surjective (projection q) :=
    (P.coboundaries ρ π q).mkQ_surjective.comp (eZ q).surjective
  have hker (q : ℕ) : B q = LinearMap.ker (projection q) := by
    change B q = LinearMap.ker ((P.coboundaries ρ π q).mkQ.comp (eZ q).toLinearMap)
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  let eH (q : ℕ) :=
    (Submodule.quotEquivOfEq (B q) (LinearMap.ker (projection q)) (hker q)).trans
      ((projection q).quotKerEquivOfSurjective (hprojection q))
  have heH (q : ℕ) (z : Z q) :
      eH q (Submodule.Quotient.mk z) = Submodule.Quotient.mk (eZ q z) := by
    simp only [eH, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  let TQ (q : ℕ) := (B q).mapQ (B q) (TZ q) (fun _ hz => hB q hz)
  let U (q : ℕ) := (eH q).conj (TQ q)
  refine ⟨U, ?_, ?_⟩
  · intro q c c' hc
    obtain ⟨z, rfl⟩ := (eZ q).surjective c
    rw [← heH]
    change (eH q).conj (TQ q) (eH q (Submodule.Quotient.mk z)) = _
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change eH q (Submodule.Quotient.mk (TZ q z)) = _
    rw [heH]
    exact congrArg Submodule.Quotient.mk (Subtype.ext hc.symm)
  · refine hopf.trans (Finset.sum_congr rfl fun q _ => congrArg ((-1 : ℂ) ^ q * ·) ?_)
    exact (LinearMap.trace_conj' (TQ q) (eH q)).symm

end RelativeComplex

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem harishChandraTwist {R : RealReductiveGroup 𝔸 G}
    {H : HilbertRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R H.toFrechet)}
    {dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R H.toFrechet)}
    (hHC : IsHarishChandraModuleOf R H.toFrechet ρ dρ)
    {θ : G →* G} (hθθ : Function.Involutive θ) (θK : R.maximalCompact →* R.maximalCompact)
    (hθK : ∀ k : R.maximalCompact, (θK k : G) = θ k)
    (D₀ : R.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra) (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra)
    (hD : ∀ X : R.lieAlgebra, D ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] D₀ X)
    (hExp : ∀ X, θ (R.exp X) = R.exp (D₀ X))
    (I : H.Space →L[ℂ] H.Space) (hI : ∀ g, I ∘L H.action g = H.action (θ g) ∘L I)
    (IK : Module.End ℂ (harishChandraSpace R H.toFrechet))
    (hIK : ∀ x, (IK x : H.toFrechet.Space) = I (x : H.toFrechet.Space)) :
    (∀ k x, IK (ρ (θK k) x) = ρ k (IK x)) ∧
      (∀ X x, IK (dρ (D X) x) = dρ X (IK x)) := by
  have hback (g : G) (x : H.Space) : I (H.action (θ g) x) = H.action g (I x) := by
    simpa only [ContinuousLinearMap.comp_apply, hθθ g] using
      DFunLike.congr_fun (hI (θ g)) x
  constructor
  · intro k x
    apply Subtype.ext
    simp only [hIK, hHC.1, hθK]
    exact hback k x.val
  · have hOne (X : R.lieAlgebra) (x : harishChandraSpace R H.toFrechet) :
        IK (dρ (D ((1 : ℂ) ⊗ₜ[ℝ] X)) x) = dρ ((1 : ℂ) ⊗ₜ[ℝ] X) (IK x) := by
      have hLeft := hasDerivAt_action_exp_zero (R := R) (H := H)
        (R.hasLieDerivativeFrechet_dπ hHC (D₀ X) x)
      have hRight := hasDerivAt_action_exp_zero (R := R) (H := H)
        (R.hasLieDerivativeFrechet_dπ hHC X (IK x))
      let Ir := I.restrictScalars ℝ
      have hComp := Ir.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hLeft
      have hCurve : Ir ∘ (fun t : ℝ => H.action (R.exp (t • D₀ X)) (x : H.toFrechet.Space)) =
          fun t : ℝ => H.action (R.exp (t • X)) (IK x : H.toFrechet.Space) := by
        funext t
        change I (H.action (R.exp (t • D₀ X)) x.val) = H.action (R.exp (t • X)) (IK x).val
        rw [hIK, ← map_smul D₀, ← hExp]
        exact hback _ _
      rw [hD]
      apply Subtype.ext
      rw [hIK]
      exact (hCurve ▸ hComp).unique hRight
    intro Z x
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [hc, map_smul, LinearMap.smul_apply, hOne]
    | add Z₁ Z₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

set_option maxHeartbeats 1000000 in
/-- The Lefschetz density gives a trace-class operator whose trace is the alternating
trace of the twisted maps on relative cohomology. -/
theorem twistedEulerPoincarePrinciple (R : RealReductiveGroup 𝔸 G) :
    TwistedEulerPoincarePrincipleStatement.{u, v, w, w₂} R := by
  intro s hComm θ hθ dθ hdθ F hFin τ dτ hF θF hθF _ θFK hθFK V hadm ρ dρ hV _
    I hI _ IK hIK
  let := hFin
  have hUnits (g : G) : R.toUnits (θ g) = s.inverseUnits (R.toUnits g) :=
    (hθ g).trans (s.units_inv (R.toUnits g)).symm
  have hθθ : Function.Involutive θ := by
    intro g
    apply R.toUnits_injective
    rw [hUnits, hUnits]
    exact s.inverseUnits.left_inv (R.toUnits g)
  obtain ⟨θK, D₀, D, hθK, hD₀, hD, hExp, hPres, hAd⟩ :=
    matrixInvolutionTwistCompatibility R s θ hUnits (fun a => (hComm a).symm)
  have hDθ : D.toLinearMap = dθ := by
    apply LinearMap.restrictScalars_injective ℝ
    apply TensorProduct.ext'
    intro c X
    change D.toLinearMap (c ⊗ₜ[ℝ] X) = dθ (c ⊗ₜ[ℝ] X)
    have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul]
    exact congrArg (c • ·) ((hD X).trans (hdθ X (D₀ X) (hD₀ X)).symm)
  obtain ⟨hVK, hVL⟩ := harishChandraTwist hV hθθ θK hθK D₀ D hD hExp I hI IK hIK
  obtain ⟨hFK, hFL⟩ := harishChandraTwist hF hθθ θK hθK D₀ D hD hExp θF hθF θFK hθFK
  let P := R.harishChandraPair
  let r := ρ.tprod τ
  let π := lieTensorRepresentation dρ dτ
  let A := TensorProduct.map IK θFK
  have hK (k : R.maximalCompact) (z : harishChandraSpace R V.toFrechet ⊗[ℂ]
      harishChandraSpace R F.toFrechet) : A (r (θK k) z) = r k (A z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp only [r, A, Representation.tprod_apply, TensorProduct.map_tmul, hVK, hFK]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hL (X : R.complexLieAlgebra) (z : harishChandraSpace R V.toFrechet ⊗[ℂ]
      harishChandraSpace R F.toFrechet) : A (π (D X) z) = π X (A z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [π, A, lieTensorRepresentation_tmul, map_add, TensorProduct.map_tmul, hVL, hFL]
    | add x y hx hy => simp only [map_add, hx, hy]
  let T (q : ℕ) := twistCochain P r π θK D A hPres hAd hK hL q
  obtain ⟨hC, hTrace⟩ := lefschetzTrace_eq_cochainTrace R F V hadm hV hF
    D.toLinearMap hPres I IK hIK θF θFK hθFK T (fun _ _ _ => rfl)
  let N := Module.finrank ℂ R.complexLieAlgebra
  have htop : Subsingleton (P.cochains r π (N + 1)) :=
    subsingleton_cochains_above_lieDimension R r π (N + 1) (Nat.lt_succ_self N)
  have hcov := (isGKModule_tensor R.harishChandraPair_isCompatible hV.2.2 hF.2.2).2.2.2
  obtain ⟨U, hU, hsum⟩ := hopfTrace_twist P r π θK D A hPres hAd hK hL hcov hC N htop
  rw [← hDθ]
  exact ⟨_, ⟨U, hU, hsum⟩, hTrace⟩

end Langlands.RealReductive
