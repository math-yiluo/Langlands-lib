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

/-- Include the target summand at one place, with zero on the remaining components. -/
def place (v : Place F) : (T.target v).Test →ₗ[ℂ] (tests T v).Test :=
  (LinearMap.single ℂ (fun i => ↥((tests T v).componentTests i)) (T.aux.localIndex v)).comp
    (LinearMap.proj ())

theorem place_apply (v : Place F) (f : (T.target v).Test) :
    place T v f (T.aux.localIndex v) = f () := by
  exact @Pi.single_eq_same (tests T v).I (fun i => ↥((tests T v).componentTests i))
    (fun _ => inferInstance) _ (T.aux.localIndex v) (f ())

/-- At one place, back to the single target component. -/
def placeInv (v : Place F) : (tests T v).Test →ₗ[ℂ] (T.target v).Test where
  toFun f _ := f (T.aux.localIndex v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Include just the joint summand at the designated tuple at infinity. -/
def joint : (T.target).infinite.Test →ₗ[ℂ] (tests T).infinite.Test :=
  (LinearMap.single ℂ (fun i => ↥((tests T).infinite.componentTests i))
    (fun w => T.aux.localIndex (.inl w))).comp (LinearMap.proj (fun _ => ()))

theorem joint_apply (f : T.target.infinite.Test) :
    joint T f (fun w => T.aux.localIndex (.inl w)) = f (fun _ => ()) := by
  exact @Pi.single_eq_same (tests T).infinite.Label (fun i => ↥((tests T).infinite.componentTests i))
    (fun _ => inferInstance) _ (fun w => T.aux.localIndex (.inl w)) (f (fun _ => ()))

/-- The joint test at infinity, back to the single target components. -/
def jointInv : (tests T).infinite.Test →ₗ[ℂ] (T.target).infinite.Test where
  toFun f _ := f fun w => T.aux.localIndex (.inl w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The comparison on one block. -/
def block : ∀ b : Block F, T.target.Local b →ₗ[ℂ] (tests T).Local b
  | none => joint T
  | some p => place T (.inr p)

/-- Restriction to the designated summand of a block. -/
def blockInv : ∀ b : Block F, (tests T).Local b →ₗ[ℂ] T.target.Local b
  | none => jointInv T
  | some p => placeInv T (.inr p)

theorem blockInv_block : ∀ (b : Block F) (f : T.target.Local b), blockInv T b (block T b f) = f
  | none, f => by
    funext j
    obtain rfl : j = fun _ => () := Subsingleton.elim _ _
    exact joint_apply T f
  | some p, f => by
    funext i
    cases i
    exact place_apply T _ f

theorem block_blockInv [Subsingleton T.aux.H.Index] :
    ∀ (b : Block F) (f : (tests T).Local b), block T b (blockInv T b f) = f
  | none, f => by
    funext j
    obtain rfl : j = fun w => T.aux.localIndex (.inl w) :=
      funext fun w => (subsingleton_localIndex T.aux.H (.inl w)).elim _ _
    exact joint_apply T (jointInv T f)
  | some p, f => by
    funext i
    obtain rfl := LocalLabels.finiteIndex_eq T p i
    exact place_apply T _ (placeInv T _ f)

variable (V : Finset (Place F))

/-- The target tensors as tensors built from the target levels. -/
def toLevels : T.target.At V →ₗ[ℂ] (tests T).At V :=
  PiTensorProduct.map fun b : ↥(blocks V) => block T b.val

/-- Restriction of tensors to the designated summand. -/
def ofLevels : (tests T).At V →ₗ[ℂ] T.target.At V :=
  PiTensorProduct.map fun b : ↥(blocks V) => blockInv T b.val

theorem ofLevels_toLevels (f : T.target.At V) : ofLevels T V (toLevels T V f) = f := by
  suffices h : ofLevels T V ∘ₗ toLevels T V = LinearMap.id from LinearMap.congr_fun h f
  refine PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
    toLevels, ofLevels, PiTensorProduct.map_tprod]
  exact congrArg _ (funext fun b => blockInv_block T b.val (g b))

theorem toLevels_ofLevels [Subsingleton T.aux.H.Index] (f : (tests T).At V) : toLevels T V (ofLevels T V f) = f := by
  suffices h : toLevels T V ∘ₗ ofLevels T V = LinearMap.id from LinearMap.congr_fun h f
  refine PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
    toLevels, ofLevels, PiTensorProduct.map_tprod]
  exact congrArg _ (funext fun b => block_blockInv T b.val (g b))

theorem toLevels_surjective [Subsingleton T.aux.H.Index] : Function.Surjective (toLevels T V) :=
  fun f => ⟨ofLevels T V f, toLevels_ofLevels T V f⟩

variable {V} (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)

/-- Inclusion after restriction preserves the value at every point on the tuple
of localizations of the designated global component. -/
theorem pointEval_toLevels (x : T.aux.H.ComponentPoints V (T.aux.H.indices V T.aux.index))
    (f : (tests T).At V) :
    (LocalLabels.ofLevels T.targetLevels T.targetCharacter).pointEval harch
      (T.aux.H.indices V T.aux.index) x (toLevels T V (ofLevels T V f)) =
    (LocalLabels.ofLevels T.targetLevels T.targetCharacter).pointEval harch
      (T.aux.H.indices V T.aux.index) x f := by
  induction f using PiTensorProduct.induction_on with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | smul_tprod r g =>
    simp only [map_smul, toLevels, ofLevels, PiTensorProduct.map_tprod, LocalLabels.pointEval_tprod]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rcases b with ⟨_ | p, hp⟩
    · exact congrArg (fun u : ↥((tests T).infinite.componentTests
        (fun w => T.aux.localIndex (.inl w))) => u.val (fun w => x ⟨.inl w, harch w⟩))
          (joint_apply T (jointInv T (g ⟨none, hp⟩)))
    · exact congrArg (fun u : ↥((tests T (.inr p)).componentTests (T.aux.localIndex (.inr p))) =>
        u.val (x ⟨.inr p, (some_mem_blocks V p).mp hp⟩))
          (place_apply T (.inr p) (placeInv T (.inr p) (g ⟨some p, hp⟩)))

/-- Realization on the full height domain by zero extension. -/
def geometric : T.target.At V →ₗ[ℂ] (T.central.torus.Domain V → ℂ) :=
  (LocalLabels.ofLevels T.targetLevels T.targetCharacter).geometric harch T.central.torus ∘ₗ
    toLevels T V

theorem geometric_toLevels (f : T.target.At V) :
    geometric T harch f =
      (LocalLabels.ofLevels T.targetLevels T.targetCharacter).geometric harch T.central.torus
        (toLevels T V f) := rfl

/-- A tuple different from the designated tuple differs at infinity. -/
theorem geometric_eq_zero (f : T.target.At V) (x : T.central.torus.Domain V)
    (hx : x.1 ≠ T.aux.H.indices V T.aux.index) : geometric T harch f x = 0 := by
  have hn : (fun w => x.1 ⟨.inl w, harch w⟩) ≠ fun w => T.aux.localIndex (.inl w) := by
    intro e
    apply hx
    funext v
    rcases v with ⟨w | p, h⟩
    · exact congrFun e w
    · exact LocalLabels.finiteIndex_eq T p _
  induction f using PiTensorProduct.induction_on with
  | add _ _ ha hb => simp only [map_add, Pi.add_apply, ha, hb, add_zero]
  | smul_tprod r g =>
    rw [map_smul, Pi.smul_apply, geometric_toLevels, toLevels, PiTensorProduct.map_tprod,
      LocalLabels.geometric_tprod]
    suffices h : joint T (g ⟨none, none_mem_blocks V⟩) (fun w => x.1 ⟨.inl w, harch w⟩) = 0 by
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨none, none_mem_blocks V⟩ : ↥(blocks V)))
        (congrArg (fun u : ↥((tests T).infinite.componentTests (fun w => x.1 ⟨.inl w, harch w⟩)) =>
          u.val (fun w => x.2.val ⟨.inl w, harch w⟩)) h), smul_zero]
    exact @Pi.single_eq_of_ne (tests T).infinite.Label
      (fun i => ↥((tests T).infinite.componentTests i)) (fun _ => inferInstance) _ _ _ hn
      (g ⟨none, none_mem_blocks V⟩ (fun _ => ()))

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
      geometric T harch f := rfl

/-- The image consists of exactly the tests supported on the designated tuple,
assuming the lifting statement for the full family. -/
theorem mem_range_toHecke_iff
    (hl : LiftStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels V)
    (φ : (GeometricTests.hecke T.targetCharacter V harch hZ K).space) :
    φ ∈ LinearMap.range (toHecke T harch hs hc hZ K hK) ↔
      ∀ x : T.central.torus.Domain V, x.1 ≠ T.aux.H.indices V T.aux.index → φ.val x = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    exact geometric_eq_zero T harch f
  · intro hφ
    obtain ⟨f, hf⟩ := hl harch hZ K hK φ.property
    refine ⟨ofLevels T V f, Subtype.ext (funext fun x => ?_)⟩
    rw [toHecke_apply]
    by_cases hx : x.1 = T.aux.H.indices V T.aux.index
    · refine Eq.trans ?_ (congrFun hf x)
      rcases x with ⟨j, y⟩
      change j = _ at hx
      subst j
      exact pointEval_toLevels T harch y.val f
    · exact (geometric_eq_zero T harch _ x hx).trans (hφ x hx).symm

theorem toHecke_surjective [Subsingleton T.aux.H.Index]
    (hl : LiftStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels V) :
    Function.Surjective (toHecke T harch hs hc hZ K hK) :=
  (RealizedTests.toHecke_surjective hs hc hl harch hZ K hK).comp (toLevels_surjective T V)

end TargetLevels
end Langlands.Stabilization.Ordinary.RealizedTests
