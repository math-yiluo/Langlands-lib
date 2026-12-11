import Langlands.Geometry.LambdaAdicPointLevelSections
import Langlands.Geometry.LambdaAdicPointStalk

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Geometry.LambdaAdicRealization

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

variable {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 K : Type u} [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
  (P : CoefficientPresentation ℓ 𝒪 K)

/-- The inverse of `pointLevelScalars` on underlying elements. -/
noncomputable def pointLevelScalarsInv (x : 𝒪) : Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1) :=
  PadicAlgCl.shrinkRingEquiv ℓ P.stage.1 (P.integerEquiv x)

theorem pointLevelScalars_inv (x : 𝒪) : (pointLevelScalars P (pointLevelScalarsInv P x)).down = x := by
  simp [pointLevelScalars, pointLevelScalarsInv, levelRingEquiv]
  rfl

/-- The two ways from the integral stage to `ℚ̄_ℓ` agree: through `integersToULift`, and through
`𝒪`, `K` and the coefficient embedding. -/
theorem integersToULift_down (r : Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1)) :
    (PadicAlgCl.integersToULift ℓ P.stage.1 r).down =
      P.embedding (algebraMap 𝒪 K (pointLevelScalars P r).down) := by
  have h := congrArg (fun f ↦ f (P.integerEquiv.symm ((PadicAlgCl.shrinkRingEquiv ℓ P.stage.1).symm r)))
    P.commutes
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] at h
  simp only [pointLevelScalars, levelRingEquiv, CoefficientPresentation.embedding,
    PadicAlgCl.integersToULift, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.trans_apply]
  exact (congrArg (fun y ↦ ((y : P.stage.1) : PadicAlgCl ℓ)) h).symm

open scoped ChangeOfRings

/-- The functor `V ↦ ℚ̄_ℓ ⊗_K (K ⊗_𝒪 V)`, lifted to universe `u + 1`: `extendedLambdaModules`
before the inverse limit. -/
noncomputable def lambdaBaseChange : ModuleCat.{u} 𝒪 ⥤ ModuleCat.{u + 1} (PadicAlgCl ℓ) where
  obj V := (ModuleCat.uliftFunctor.{u + 1, u, 0} (PadicAlgCl ℓ)).obj
    ((ModuleCat.extendScalars P.embedding).obj (ModuleCat.of K (K ⊗[𝒪] V)))
  map g := (ModuleCat.uliftFunctor.{u + 1, u, 0} (PadicAlgCl ℓ)).map
    ((ModuleCat.extendScalars P.embedding).map (ModuleCat.ofHom (g.hom.baseChange K)))
  map_id V := by
    rw [ModuleCat.hom_id, LinearMap.baseChange_id]
    exact ((ModuleCat.extendScalars P.embedding).map_id _).symm ▸
      (ModuleCat.uliftFunctor.{u + 1, u, 0} (PadicAlgCl ℓ)).map_id _
  map_comp f g := by
    rw [ModuleCat.hom_comp, LinearMap.baseChange_comp, ModuleCat.ofHom_comp, Functor.map_comp,
      Functor.map_comp]

/-- `extendedLambdaModules` is the inverse limit followed by `lambdaBaseChange`. -/
noncomputable def extendedLambdaModulesIso :
    extendedLambdaModules P ≅ lim ⋙ lambdaBaseChange P :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl)

/-- A pure tensor in `lambdaBaseChange`. -/
noncomputable def lambdaTmul (V : ModuleCat.{u} 𝒪) (q : PadicAlgCl ℓ) (z : K ⊗[𝒪] V) :
    (lambdaBaseChange P).obj V :=
  ULift.up (q ⊗ₜ[K, P.embedding] z)

theorem smul_lambdaTmul (V : ModuleCat.{u} 𝒪) (c q : PadicAlgCl ℓ) (z : K ⊗[𝒪] V) :
    c • lambdaTmul P V q z = lambdaTmul P V (c * q) z :=
  rfl

theorem lambdaTmul_smul (V : ModuleCat.{u} 𝒪) (q : PadicAlgCl ℓ) (b : K) (z : K ⊗[𝒪] V) :
    lambdaTmul P V q (b • z) = lambdaTmul P V (P.embedding b * q) z :=
  congrArg ULift.up (TensorProduct.smul_tmul (R := K) (R' := K)
    (M := (ModuleCat.restrictScalars P.embedding).obj (ModuleCat.of (PadicAlgCl ℓ) (PadicAlgCl ℓ)))
    b q z).symm

theorem lambdaTmul_add_right (V : ModuleCat.{u} 𝒪) (q : PadicAlgCl ℓ) (z z' : K ⊗[𝒪] V) :
    lambdaTmul P V q (z + z') = lambdaTmul P V q z + lambdaTmul P V q z' :=
  congrArg ULift.up (TensorProduct.tmul_add _ _ _)

theorem lambdaTmul_add_left (V : ModuleCat.{u} 𝒪) (q q' : PadicAlgCl ℓ) (z : K ⊗[𝒪] V) :
    lambdaTmul P V (q + q') z = lambdaTmul P V q z + lambdaTmul P V q' z :=
  congrArg ULift.up (TensorProduct.add_tmul _ _ _)

theorem lambdaTmul_one_smul (V : ModuleCat.{u} 𝒪) (q : PadicAlgCl ℓ) (x : 𝒪) (v : V) :
    lambdaTmul P V q ((1 : K) ⊗ₜ[𝒪] (x • v)) =
      lambdaTmul P V (P.embedding (algebraMap 𝒪 K x) * q) ((1 : K) ⊗ₜ[𝒪] v) := by
  have h : (1 : K) ⊗ₜ[𝒪] (x • v) = algebraMap 𝒪 K x • ((1 : K) ⊗ₜ[𝒪] v) := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      Algebra.smul_def, smul_eq_mul]
  rw [h, lambdaTmul_smul]

/-- The lifted module `V`, viewed over the integral stage. -/
noncomputable abbrev stageLift :
    ModuleCat.{u} 𝒪 ⥤ ModuleCat.{u + 1} (Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1)) :=
  EtaleCoefficientUniverseLift.coefficientLift 𝒪 ⋙ ModuleCat.restrictScalars (pointLevelScalars P)

/-- The lifted module `V`, extended to `ℚ̄_ℓ` from the integral stage. -/
noncomputable abbrev stageBaseChange : ModuleCat.{u} 𝒪 ⥤ ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  stageLift P ⋙ ModuleCat.extendScalars (PadicAlgCl.integersToULift ℓ P.stage.1) ⋙
    ModuleCat.restrictScalars (uliftScalars ℓ)

/-- A pure tensor in `stageBaseChange`. -/
noncomputable def stageTmul (V : ModuleCat.{u} 𝒪) (c : ULift.{u + 1} (PadicAlgCl ℓ))
    (n : (stageLift P).obj V) : (stageBaseChange P).obj V :=
  c ⊗ₜ[Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1), PadicAlgCl.integersToULift ℓ P.stage.1] n

/-- An element of `V`, lifted. -/
noncomputable def stageUp (V : ModuleCat.{u} 𝒪) (v : V) : (stageLift P).obj V :=
  ULift.up v

theorem stageUp_down (V : ModuleCat.{u} 𝒪) (v : V) : ULift.down (stageUp P V v) = v :=
  rfl

theorem stageUp_add (V : ModuleCat.{u} 𝒪) (v v' : V) :
    stageUp P V (v + v') = stageUp P V v + stageUp P V v' :=
  rfl

theorem stageLift_smul_down (V : ModuleCat.{u} 𝒪)
    (r : Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1)) (n : (stageLift P).obj V) :
    ULift.down (r • n) = (pointLevelScalars P r).down • (ULift.down n : V) :=
  rfl

theorem smul_stageTmul (V : ModuleCat.{u} 𝒪) (q : PadicAlgCl ℓ) (c : ULift.{u + 1} (PadicAlgCl ℓ))
    (n : (stageLift P).obj V) :
    q • stageTmul P V c n = stageTmul P V (ULift.up q * c) n :=
  rfl

theorem stageTmul_smul (V : ModuleCat.{u} 𝒪) (c : ULift.{u + 1} (PadicAlgCl ℓ))
    (r : Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1)) (n : (stageLift P).obj V) :
    stageTmul P V c (r • n) = stageTmul P V (PadicAlgCl.integersToULift ℓ P.stage.1 r * c) n :=
  (TensorProduct.smul_tmul (R := Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1))
    (R' := Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1))
    (M := (ModuleCat.restrictScalars (PadicAlgCl.integersToULift ℓ P.stage.1)).obj
      (ModuleCat.of (ULift.{u + 1} (PadicAlgCl ℓ)) (ULift.{u + 1} (PadicAlgCl ℓ)))) r c n).symm

theorem stageTmul_add_right (V : ModuleCat.{u} 𝒪) (c : ULift.{u + 1} (PadicAlgCl ℓ))
    (n n' : (stageLift P).obj V) :
    stageTmul P V c (n + n') = stageTmul P V c n + stageTmul P V c n' :=
  TensorProduct.tmul_add _ _ _

theorem stageTmul_add_left (V : ModuleCat.{u} 𝒪) (c c' : ULift.{u + 1} (PadicAlgCl ℓ))
    (n : (stageLift P).obj V) :
    stageTmul P V (c + c') n = stageTmul P V c n + stageTmul P V c' n :=
  TensorProduct.add_tmul _ _ _

/-- Induction on elements of `stageBaseChange`. -/
theorem stageBaseChange_induction (V : ModuleCat.{u} 𝒪) {p : (stageBaseChange P).obj V → Prop}
    (t : (stageBaseChange P).obj V)
    (htmul : ∀ c n, p (stageTmul P V c n)) (hadd : ∀ x y, p x → p y → p (x + y)) : p t :=
  TensorProduct.inductionOn (R := Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1))
    (M := (ModuleCat.restrictScalars (PadicAlgCl.integersToULift ℓ P.stage.1)).obj
      (ModuleCat.of (ULift.{u + 1} (PadicAlgCl ℓ)) (ULift.{u + 1} (PadicAlgCl ℓ))))
    (N := (stageLift P).obj V) t htmul hadd

/-- Induction on elements of `lambdaBaseChange`. -/
theorem lambdaBaseChange_induction (V : ModuleCat.{u} 𝒪) {p : (lambdaBaseChange P).obj V → Prop}
    (t : (lambdaBaseChange P).obj V)
    (htmul : ∀ q b v, p (lambdaTmul P V q (b ⊗ₜ[𝒪] v))) (hadd : ∀ x y, p x → p y → p (x + y)) :
    p t := by
  obtain ⟨s⟩ := t
  refine TensorProduct.inductionOn (R := K)
    (M := (ModuleCat.restrictScalars P.embedding).obj (ModuleCat.of (PadicAlgCl ℓ) (PadicAlgCl ℓ)))
    (N := ModuleCat.of K (K ⊗[𝒪] V)) (motive := fun s ↦ p (ULift.up s)) s ?_
    (fun x y hx hy ↦ hadd _ _ hx hy)
  intro q z
  refine TensorProduct.inductionOn (R := 𝒪) (M := K) (N := V)
    (motive := fun z ↦ p (lambdaTmul P V q z)) z (fun b v ↦ htmul q b v)
    (fun x y hx hy ↦ (lambdaTmul_add_right P V q x y).symm ▸ hadd _ _ hx hy)

/-- The comparison from `stageBaseChange` to `lambdaBaseChange` on underlying groups:
`c ⊗ v ↦ c ⊗ (1 ⊗ v)`. -/
noncomputable def stageToLambdaAddHom (V : ModuleCat.{u} 𝒪) :
    (stageBaseChange P).obj V →+ (lambdaBaseChange P).obj V :=
  TensorProduct.liftAddHom (R := Shrink.{u + 1} (PadicAlgCl.integers ℓ P.stage.1))
    (M := (ModuleCat.restrictScalars (PadicAlgCl.integersToULift ℓ P.stage.1)).obj
      (ModuleCat.of (ULift.{u + 1} (PadicAlgCl ℓ)) (ULift.{u + 1} (PadicAlgCl ℓ))))
    (N := (stageLift P).obj V)
    (AddMonoidHom.mk' (fun c ↦ AddMonoidHom.mk'
        (fun n ↦ lambdaTmul P V (ULift.down c) ((1 : K) ⊗ₜ[𝒪] (ULift.down n : V)))
        (fun n n' ↦ by
          rw [show (ULift.down (n + n') : V) = ULift.down n + ULift.down n' from rfl,
            TensorProduct.tmul_add, lambdaTmul_add_right]))
      (fun c c' ↦ AddMonoidHom.ext fun n ↦
        lambdaTmul_add_left P V (ULift.down c) (ULift.down c') _))
    (fun r c n ↦ by
      have hc : ULift.down (r • c) =
          (PadicAlgCl.integersToULift ℓ P.stage.1 r).down * ULift.down c := rfl
      show lambdaTmul P V (ULift.down (r • c)) ((1 : K) ⊗ₜ[𝒪] (ULift.down n : V)) =
        lambdaTmul P V (ULift.down c) ((1 : K) ⊗ₜ[𝒪] (ULift.down (r • n) : V))
      rw [stageLift_smul_down, lambdaTmul_one_smul, hc, integersToULift_down])

theorem stageToLambdaAddHom_tmul (V : ModuleCat.{u} 𝒪) (c : ULift.{u + 1} (PadicAlgCl ℓ))
    (n : (stageLift P).obj V) :
    stageToLambdaAddHom P V (stageTmul P V c n) =
      lambdaTmul P V c.down ((1 : K) ⊗ₜ[𝒪] (ULift.down n : V)) :=
  rfl

/-- The comparison `stageBaseChange V ⟶ lambdaBaseChange V`, as a linear map. -/
noncomputable def stageToLambdaLinear (V : ModuleCat.{u} 𝒪) :
    (stageBaseChange P).obj V →ₗ[PadicAlgCl ℓ] (lambdaBaseChange P).obj V :=
    { toFun := stageToLambdaAddHom P V
      map_add' := map_add _
      map_smul' := fun q t ↦ by
        refine stageBaseChange_induction P V
          (p := fun t ↦ stageToLambdaAddHom P V (q • t) = q • stageToLambdaAddHom P V t) t ?_ ?_
        · intro c n
          rfl
        · intro x y hx hy
          simp only [smul_add, map_add, hx, hy] }

/-- The inner part of the inverse comparison: `b ⊗ v ↦ b ⊗ v` from `K ⊗_𝒪 V`. -/
noncomputable def lambdaToStageInner (V : ModuleCat.{u} 𝒪) :
    K ⊗[𝒪] V →+ (stageBaseChange P).obj V :=
  TensorProduct.liftAddHom (R := 𝒪) (M := K) (N := V)
    (AddMonoidHom.mk' (fun b ↦ AddMonoidHom.mk'
        (fun v ↦ stageTmul P V (ULift.up (P.embedding b)) (stageUp P V v))
        (fun v v' ↦ by rw [stageUp_add, stageTmul_add_right]))
      (fun b b' ↦ AddMonoidHom.ext fun v ↦ by
        have h : (ULift.up (P.embedding (b + b')) : ULift.{u + 1} (PadicAlgCl ℓ)) =
            ULift.up (P.embedding b) + ULift.up (P.embedding b') :=
          ULift.ext (map_add _ _ _)
        show stageTmul P V (ULift.up (P.embedding (b + b'))) (stageUp P V v) =
          stageTmul P V (ULift.up (P.embedding b)) (stageUp P V v) +
            stageTmul P V (ULift.up (P.embedding b')) (stageUp P V v)
        rw [h, stageTmul_add_left]))
    (fun x b v ↦ by
      show stageTmul P V (ULift.up (P.embedding (x • b))) (stageUp P V v) =
        stageTmul P V (ULift.up (P.embedding b)) (stageUp P V (x • v))
      have hv : stageUp P V (x • v) = pointLevelScalarsInv P x • stageUp P V v :=
        ULift.ext (by rw [stageLift_smul_down, stageUp_down, stageUp_down, pointLevelScalars_inv])
      have hr : PadicAlgCl.integersToULift ℓ P.stage.1 (pointLevelScalarsInv P x) =
          ULift.up (P.embedding (algebraMap 𝒪 K x)) :=
        ULift.ext (by rw [integersToULift_down, pointLevelScalars_inv])
      rw [hv, stageTmul_smul, hr, Algebra.smul_def, map_mul]
      rfl)

theorem lambdaToStageInner_tmul (V : ModuleCat.{u} 𝒪) (b : K) (v : V) :
    lambdaToStageInner P V (b ⊗ₜ[𝒪] v) = stageTmul P V (ULift.up (P.embedding b)) (stageUp P V v) :=
  rfl

theorem lambdaToStageInner_smul (V : ModuleCat.{u} 𝒪) (b : K) (z : K ⊗[𝒪] V) :
    lambdaToStageInner P V (b • z) = P.embedding b • lambdaToStageInner P V z := by
  refine TensorProduct.inductionOn (R := 𝒪) (M := K) (N := V)
    (motive := fun z ↦ lambdaToStageInner P V (b • z) = P.embedding b • lambdaToStageInner P V z)
    z ?_ ?_
  · intro b' v
    rw [TensorProduct.smul_tmul', lambdaToStageInner_tmul, lambdaToStageInner_tmul, smul_stageTmul,
      smul_eq_mul, map_mul]
    rfl
  · intro x y hx hy
    simp only [smul_add, map_add, hx, hy]

/-- The inverse comparison on underlying groups: `q ⊗ (b ⊗ v) ↦ q b ⊗ v`. -/
noncomputable def lambdaToStageAddHom (V : ModuleCat.{u} 𝒪) :
    (lambdaBaseChange P).obj V →+ (stageBaseChange P).obj V :=
  (TensorProduct.liftAddHom (R := K)
    (M := (ModuleCat.restrictScalars P.embedding).obj (ModuleCat.of (PadicAlgCl ℓ) (PadicAlgCl ℓ)))
    (N := ModuleCat.of K (K ⊗[𝒪] V))
    (AddMonoidHom.mk' (fun q ↦ AddMonoidHom.mk'
        (fun z ↦ (show PadicAlgCl ℓ from q) • lambdaToStageInner P V z)
        (fun z z' ↦ by rw [map_add, smul_add]))
      (fun q q' ↦ AddMonoidHom.ext fun z ↦ add_smul (show PadicAlgCl ℓ from q) q' _))
    (fun b q z ↦ by
      change (P.embedding b * (show PadicAlgCl ℓ from q)) • lambdaToStageInner P V z =
        (show PadicAlgCl ℓ from q) • lambdaToStageInner P V (b • z)
      rw [lambdaToStageInner_smul, smul_smul, mul_comm])).comp
    (AddEquiv.ulift.toAddMonoidHom)

/-- The inverse comparison `lambdaBaseChange V ⟶ stageBaseChange V`, as a linear map. -/
noncomputable def lambdaToStageLinear (V : ModuleCat.{u} 𝒪) :
    (lambdaBaseChange P).obj V →ₗ[PadicAlgCl ℓ] (stageBaseChange P).obj V :=
    { toFun := lambdaToStageAddHom P V
      map_add' := map_add _
      map_smul' := fun q t ↦ by
        refine lambdaBaseChange_induction P V
          (p := fun t ↦ lambdaToStageAddHom P V (q • t) = q • lambdaToStageAddHom P V t) t ?_ ?_
        · intro q' b v
          change (q * q') • lambdaToStageInner P V (b ⊗ₜ[𝒪] v) =
            q • q' • lambdaToStageInner P V (b ⊗ₜ[𝒪] v)
          rw [mul_smul]
        · intro x y hx hy
          simp only [smul_add, map_add, hx, hy] }

theorem lambdaToStage_comp_stageToLambda (V : ModuleCat.{u} 𝒪) :
    (lambdaToStageLinear P V).comp (stageToLambdaLinear P V) = LinearMap.id :=
  LinearMap.ext fun t ↦ stageBaseChange_induction P V
    (p := fun t ↦ lambdaToStageLinear P V (stageToLambdaLinear P V t) = t) t
    (fun c n ↦ by
      show ULift.down c • stageTmul P V (ULift.up (P.embedding 1)) (stageUp P V (ULift.down n)) =
        stageTmul P V c n
      have hc : ULift.up (ULift.down c) * ULift.up (P.embedding 1) = c :=
        ULift.ext (by rw [map_one]; exact mul_one _)
      rw [smul_stageTmul, hc]
      rfl)
    (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy])

theorem stageToLambda_comp_lambdaToStage (V : ModuleCat.{u} 𝒪) :
    (stageToLambdaLinear P V).comp (lambdaToStageLinear P V) = LinearMap.id :=
  LinearMap.ext fun t ↦ lambdaBaseChange_induction P V
    (p := fun t ↦ stageToLambdaLinear P V (lambdaToStageLinear P V t) = t) t
    (fun q b v ↦ by
      show stageToLambdaAddHom P V (q • stageTmul P V (ULift.up (P.embedding b)) (stageUp P V v)) =
        lambdaTmul P V q (b ⊗ₜ[𝒪] v)
      have hb : b ⊗ₜ[𝒪] v = b • ((1 : K) ⊗ₜ[𝒪] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [smul_stageTmul, stageToLambdaAddHom_tmul, hb, lambdaTmul_smul, mul_comm (P.embedding b) q]
      rfl)
    (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy])

/-- Extending the lifted module from the integral stage to `ℚ̄_ℓ` is the same as extending it
from `𝒪` to `K` and then along the coefficient embedding, naturally in the module. -/
noncomputable def stageBaseChangeIso : stageBaseChange P ≅ lambdaBaseChange P :=
  NatIso.ofComponents
    (fun V ↦ (LinearEquiv.ofLinearMap (stageToLambdaLinear P V) (lambdaToStageLinear P V)
      (stageToLambda_comp_lambdaToStage P V) (lambdaToStage_comp_stageToLambda P V)).toModuleIso)
    (fun {V V'} g ↦ ModuleCat.hom_ext (LinearMap.ext fun t ↦
      stageBaseChange_induction P V
        (p := fun t ↦ stageToLambdaLinear P V' ((stageBaseChange P).map g t) =
          (lambdaBaseChange P).map g (stageToLambdaLinear P V t)) t (fun c n ↦ rfl)
        (fun x y hx hy ↦ by rw [map_add, map_add, map_add, map_add, hx, hy])))

/-- The extended `λ`-adic modules of a tower are the inverse limit of the lifted levels, viewed
over the integral stage and extended to `ℚ̄_ℓ`. -/
noncomputable def limStageBaseChangeIso :
    lim ⋙ stageBaseChange P ≅ extendedLambdaModules P :=
  Functor.isoWhiskerLeft lim (stageBaseChangeIso P) ≪≫ (extendedLambdaModulesIso P).symm

end Langlands.Geometry.LambdaAdicRealization
