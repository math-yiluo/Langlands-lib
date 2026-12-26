import Langlands.Stabilization.Ordinary.RealizedTests

/-! # The target tests as tests built from levels on the auxiliary group -/

noncomputable section
set_option autoImplicit false

open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.RestrictedTensor Langlands.FiniteTensor
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.RealizedTests

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character} (T : TransferSetup R ζ)

namespace TargetLevels

/-- The tests built from the target levels on the auxiliary group. -/
abbrev tests : PlaceTests F := T.targetLevels.tests T.targetCharacter

/-- At one place: the single target component is the component at the local index. -/
def place (v : Place F) : (T.target v).Test →ₗ[ℂ] (tests T v).Test where
  toFun f i := by
    have e : i = T.aux.localIndex v := T.aux.localIndex_eq v i
    subst e
    exact f ()
  map_add' f g := by
    funext i
    obtain rfl := T.aux.localIndex_eq v i
    rfl
  map_smul' r f := by
    funext i
    obtain rfl := T.aux.localIndex_eq v i
    rfl

/-- At one place, back to the single target component. -/
def placeInv (v : Place F) : (tests T v).Test →ₗ[ℂ] (T.target v).Test where
  toFun f _ := f (T.aux.localIndex v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The joint test at infinity. -/
def joint : (T.target).infinite.Test →ₗ[ℂ] (tests T).infinite.Test where
  toFun f j := by
    have e : j = fun w => T.aux.localIndex (.inl w) :=
      funext fun w => T.aux.localIndex_eq (.inl w) (j w)
    subst e
    exact f fun _ => ()
  map_add' f g := by
    funext j
    obtain rfl : j = fun w => T.aux.localIndex (.inl w) :=
      funext fun w => T.aux.localIndex_eq (.inl w) (j w)
    rfl
  map_smul' r f := by
    funext j
    obtain rfl : j = fun w => T.aux.localIndex (.inl w) :=
      funext fun w => T.aux.localIndex_eq (.inl w) (j w)
    rfl

/-- The joint test at infinity, back to the single target components. -/
def jointInv : (tests T).infinite.Test →ₗ[ℂ] (T.target).infinite.Test where
  toFun f _ := f fun w => T.aux.localIndex (.inl w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The comparison on one block. -/
def block : ∀ b : Block F, T.target.Local b →ₗ[ℂ] (tests T).Local b
  | none => joint T
  | some p => place T (.inr p)

/-- The inverse comparison on one block. -/
def blockInv : ∀ b : Block F, (tests T).Local b →ₗ[ℂ] T.target.Local b
  | none => jointInv T
  | some p => placeInv T (.inr p)

theorem block_blockInv : ∀ (b : Block F) (f : (tests T).Local b), block T b (blockInv T b f) = f
  | none, f => by
    funext j
    obtain rfl : j = fun w => T.aux.localIndex (.inl w) :=
      funext fun w => T.aux.localIndex_eq (.inl w) (j w)
    rfl
  | some p, f => by
    funext i
    obtain rfl := T.aux.localIndex_eq (.inr p) i
    rfl

variable (V : Finset (Place F))

/-- The target tensors as tensors built from the target levels. -/
def toLevels : T.target.At V →ₗ[ℂ] (tests T).At V :=
  PiTensorProduct.map fun b : ↥(blocks V) => block T b.val

/-- The inverse comparison of tensors. -/
def ofLevels : (tests T).At V →ₗ[ℂ] T.target.At V :=
  PiTensorProduct.map fun b : ↥(blocks V) => blockInv T b.val

theorem toLevels_ofLevels (f : (tests T).At V) : toLevels T V (ofLevels T V f) = f := by
  suffices h : toLevels T V ∘ₗ ofLevels T V = LinearMap.id from LinearMap.congr_fun h f
  refine PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
    toLevels, ofLevels, PiTensorProduct.map_tprod]
  exact congrArg _ (funext fun b => block_blockInv T b.val (g b))

theorem toLevels_surjective : Function.Surjective (toLevels T V) :=
  fun f => ⟨ofLevels T V f, toLevels_ofLevels T V f⟩

variable {V} (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)

/-- Evaluation in the target coordinates is evaluation of the compared tensor. -/
theorem pointEval_toLevels (j : T.aux.H.Indices V) (x : T.aux.H.ComponentPoints V j)
    (f : T.target.At V) :
    (LocalLabels.target T).pointEval harch j x f =
      (LocalLabels.ofLevels T.targetLevels T.targetCharacter).pointEval harch j x
        (toLevels T V f) := by
  suffices h : (LocalLabels.target T).pointEval harch j x =
      (LocalLabels.ofLevels T.targetLevels T.targetCharacter).pointEval harch j x ∘ₗ
        toLevels T V from LinearMap.congr_fun h f
  refine PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, toLevels,
    PiTensorProduct.map_tprod, LocalLabels.pointEval_tprod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rcases b with ⟨_ | p, hp⟩
  · have key : ∀ (lab : ∀ w, (T.aux.H.localGroup (.inl w)).Index)
        (y : ∀ w, ((T.aux.H.localGroup (.inl w)).component (lab w)).points)
        (J : (T.target).infinite.Test),
        (J fun _ => ()).val (fun w => (LocalLabels.target T).point (.inl w) (lab w) (y w)) =
          (joint T J lab).val y := by
      intro lab y J
      obtain rfl : lab = fun w => T.aux.localIndex (.inl w) :=
        funext fun w => T.aux.localIndex_eq (.inl w) (lab w)
      rfl
    exact key (fun w => j ⟨.inl w, harch w⟩) (fun w => x ⟨.inl w, harch w⟩) _
  · have key : ∀ (i : (T.aux.H.localGroup (.inr p)).Index)
        (y : ((T.aux.H.localGroup (.inr p)).component i).points) (φ : (T.target (.inr p)).Test),
        (T.target (.inr p)).eval () ((LocalLabels.target T).point (.inr p) i y) φ =
          (tests T (.inr p)).eval i y (place T (.inr p) φ) := by
      intro i y φ
      obtain rfl := T.aux.localIndex_eq (.inr p) i
      rfl
    exact key _ _ _

/-- The target realization on the height domain of the auxiliary torus factors
through the tensors built from the target levels. -/
theorem geometric_toLevels (f : T.target.At V) :
    (LocalLabels.target T).geometric harch T.central.torus f =
      (LocalLabels.ofLevels T.targetLevels T.targetCharacter).geometric harch T.central.torus
        (toLevels T V f) :=
  funext fun y => pointEval_toLevels T harch y.1 y.2.val f

variable (hs : SmoothStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels V)
  (hc : CompactSupportStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels V)
  (hZ : ∀ j z, T.central.torus.embedAt V j z ∈ T.central.torus.domain V j)
  (K : GeometricTests.ArchCompact T.central.torus V) (hK : LocalLabels.ArchCompatible harch T.targetLevels K)

/-- The realization of target tensors as Hecke functions on the height domain of
the auxiliary central torus. -/
def toHecke : T.target.At V →ₗ[ℂ] (GeometricTests.hecke T.targetCharacter V harch hZ K).space :=
  (RealizedTests.toHecke hs hc harch hZ K hK).comp (toLevels T V)

theorem toHecke_apply (f : T.target.At V) :
    (toHecke T harch hs hc hZ K hK f).val =
      (LocalLabels.target T).geometric harch T.central.torus f :=
  (geometric_toLevels T harch f).symm

theorem toHecke_surjective
    (hl : LiftStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels V) :
    Function.Surjective (toHecke T harch hs hc hZ K hK) :=
  (RealizedTests.toHecke_surjective hs hc hl harch hZ K hK).comp (toLevels_surjective T V)

end TargetLevels
end Langlands.Stabilization.Ordinary.RealizedTests
