import Langlands.Endoscopy.Global.TransferSetup
import Langlands.Stabilization.Geometric.HeckeTests
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Ordinary transfer tensors as functions on the geometric height domain -/

noncomputable section
set_option autoImplicit false

open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.RestrictedTensor Langlands.FiniteTensor
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.RealizedTests

variable {F : Type} [Field F] [NumberField F]

/-- The local component labels and point maps comparing a family of place tests
with the local components of a global K-group. -/
structure LocalLabels (B : PlaceTests F) (G : GlobalKGroup F) where
  label : ∀ v, (G.localGroup v).Index → (B v).I
  point : ∀ v j, ((G.localGroup v).component j).points →* ((B v).C (label v j)).points

namespace LocalLabels

/-- Tests built from levels on the components of a K-group itself: identity labels. -/
def ofLevels {G : GlobalKGroup F} {Z : GlobalCentralTorus G} (Lv : TransferLevels G)
    (ζ : Z.Character) : LocalLabels (Lv.tests ζ) G where
  label _ j := j
  point _ _ := MonoidHom.id _

variable {S : Setting F} {d : S.Datum} {Z : GlobalCentralTorus S.G}
  {R : Realization d} {ζ : Z.Character}

/-- The source tests are defined on the very components of the K-group. -/
def source (T : TransferSetup R ζ) : LocalLabels T.source S.G :=
  ofLevels T.sourceLevels ζ

/-- The designated local label is the only possible label at a finite place.
Indeed, a change of finite label would give distinct global indices with identical
archimedean labels. -/
theorem finiteIndex_eq (T : TransferSetup R ζ) (p : FinitePlace F)
    (j : (T.aux.H.localGroup (.inr p)).Index) : j = T.aux.localIndex (.inr p) := by
  let E := Finset.univ.image (Sum.inl : NumberField.InfinitePlace F → Place F)
  have hE : ∀ w, Sum.inl w ∈ E := fun w => Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
  obtain ⟨i, hi⟩ := T.aux.H.components.2 (Function.update T.aux.localIndex (.inr p) j)
  have he : i = T.aux.index := by
    apply T.aux.H.oneToOne E hE
    funext v
    obtain ⟨v, hv⟩ := v
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
    exact (congrFun hi (.inl w)).trans (Function.update_of_ne (by simp) _ _)
  subst i
  have h := congrFun hi (.inr p)
  rw [Function.update_self] at h
  exact h.symm

/-- In a singleton family every point can be read as a point on the target. -/
def target (T : TransferSetup R ζ) [Subsingleton T.aux.H.Index] : LocalLabels T.target T.aux.H where
  label _ _ := ()
  point v j := by
    have e : j = T.aux.localIndex v := (subsingleton_localIndex T.aux.H v).elim _ _
    subst e
    exact MonoidHom.id _

theorem target_point_self (T : TransferSetup R ζ) [Subsingleton T.aux.H.Index] (v : Place F)
    (x : ((T.aux.H.localGroup v).component (T.aux.localIndex v)).points) :
    (target T).point v (T.aux.localIndex v) x = x := rfl

variable {B : PlaceTests F} {G : GlobalKGroup F} (c : LocalLabels B G)
  {V : Finset (Place F)} (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)

/-- Evaluate the joint test at infinity at a tuple of local components and points. -/
def joint (j : G.Indices V) (x : G.ComponentPoints V j) : B.infinite.Test →ₗ[ℂ] ℂ where
  toFun f := (f (fun w => c.label (.inl w) (j ⟨.inl w, harch w⟩))).val
    (fun w => c.point (.inl w) _ (x ⟨.inl w, harch w⟩))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The evaluation functional on one block: the whole infinite part, or one finite place. -/
def block (j : G.Indices V) (x : G.ComponentPoints V j) :
    ∀ b : ↥(blocks V), B.Local b.val →ₗ[ℂ] ℂ
  | ⟨none, _⟩ => c.joint harch j x
  | ⟨some p, hp⟩ => (B (.inr p)).eval (c.label (.inr p) (j ⟨.inr p, (some_mem_blocks V p).mp hp⟩))
      (c.point (.inr p) _ (x ⟨.inr p, (some_mem_blocks V p).mp hp⟩))

/-- Evaluation of a tensor at a point of `G_V`, with its tuple of local components. -/
def pointEval (j : G.Indices V) (x : G.ComponentPoints V j) : B.At V →ₗ[ℂ] ℂ :=
  productFunctional (fun b : ↥(blocks V) => c.block harch j x b)

theorem pointEval_tprod (j : G.Indices V) (x : G.ComponentPoints V j)
    (f : ∀ b : ↥(blocks V), B.Local b.val) :
    c.pointEval harch j x (PiTensorProduct.tprod ℂ f) = ∏ b, c.block harch j x b (f b) :=
  productFunctional_tprod _ f

/-- The function on the disjoint union `G_V` of the components. -/
def points : B.At V →ₗ[ℂ] (G.Points V → ℂ) :=
  LinearMap.pi fun y => c.pointEval harch y.1 y.2

/-- Restriction to the height domain `G_V^Z`. -/
def geometric (Z : GlobalCentralTorus G) : B.At V →ₗ[ℂ] (Z.Domain V → ℂ) :=
  LinearMap.pi fun y => c.pointEval harch y.1 y.2.val

theorem geometric_apply (Z : GlobalCentralTorus G) (f : B.At V) (y : Z.Domain V) :
    c.geometric harch Z f y = c.points harch f (GeometricTests.forgetHeight Z V y) := rfl

/-- On an elementary tensor the realization multiplies the joint value at infinity
by the values of the finite factors at the coordinates of the point. -/
theorem geometric_tprod (Z : GlobalCentralTorus G) (f : ∀ b : ↥(blocks V), B.Local b.val)
    (y : Z.Domain V) :
    c.geometric harch Z (PiTensorProduct.tprod ℂ f) y =
      ∏ b, c.block harch y.1 y.2.val b (f b) :=
  c.pointEval_tprod harch y.1 y.2.val f

omit c in
/-- A product over the blocks is the joint factor times the factors at the finite places. -/
theorem prod_blocks {M : Type} [CommMonoid M] (V : Finset (Place F)) (h : ↥(blocks V) → M) :
    ∏ b, h b = h ⟨none, none_mem_blocks V⟩ *
      ∏ p : ↥V.toRight,
        h ⟨some p.1, (some_mem_blocks V p.1).mpr (Finset.mem_toRight.mp p.2)⟩ := by
  let e : ↥(blocks V) ≃ Option ↥V.toRight :=
    { toFun := fun b => match b with
        | ⟨none, _⟩ => none
        | ⟨some p, hp⟩ => some ⟨p, Finset.mem_toRight.mpr ((some_mem_blocks V p).mp hp)⟩
      invFun := fun o => match o with
        | none => ⟨none, none_mem_blocks V⟩
        | some p => ⟨some p.1, (some_mem_blocks V p.1).mpr (Finset.mem_toRight.mp p.2)⟩
      left_inv := by rintro ⟨_ | p, hp⟩ <;> rfl
      right_inv := by rintro (_ | p) <;> rfl }
  rw [← e.symm.prod_comp, Fintype.prod_option]
  rfl

omit c in
/-- A product over the places of `V` splits into infinite and finite places. -/
theorem prod_places {M : Type} [CommMonoid M] (g : ↥V → M) :
    ∏ v, g v = (∏ w, g ⟨Sum.inl w, harch w⟩) *
      ∏ p : ↥V.toRight, g ⟨Sum.inr p.1, Finset.mem_toRight.mp p.2⟩ := by
  let e : ↥V ≃ NumberField.InfinitePlace F ⊕ ↥V.toRight :=
    { toFun := fun v => match v with
        | ⟨Sum.inl w, _⟩ => Sum.inl w
        | ⟨Sum.inr p, hp⟩ => Sum.inr ⟨p, Finset.mem_toRight.mpr hp⟩
      invFun := fun s => match s with
        | Sum.inl w => ⟨Sum.inl w, harch w⟩
        | Sum.inr p => ⟨Sum.inr p.1, Finset.mem_toRight.mp p.2⟩
      left_inv := by rintro ⟨_ | p, hp⟩ <;> rfl
      right_inv := by rintro (_ | p) <;> rfl }
  rw [← e.symm.prod_comp, Fintype.prod_sum_type]
  rfl

omit c

/-- The archimedean coordinates of the chosen maximal compact subgroups of the
height domain lie in the archimedean levels. -/
def ArchCompatible {Z : GlobalCentralTorus G} (Lv : TransferLevels G)
    (K : GeometricTests.ArchCompact Z V) : Prop :=
  ∀ j (k : K.group j) (w : NumberField.InfinitePlace F),
    k.val.val ⟨Sum.inl w, harch w⟩ ∈ Lv.K (Sum.inl w) (j ⟨Sum.inl w, harch w⟩)

/-- Translation by the central torus multiplies the evaluation by the inverse character. -/
theorem pointEval_central {Z : GlobalCentralTorus G} (Lv : TransferLevels G) (ζ : Z.Character)
    (j : G.Indices V) (x : G.ComponentPoints V j) (z : Z.Points V) (f : (Lv.tests ζ).At V) :
    (ofLevels Lv ζ).pointEval harch j (Z.embedAt V j z * x) f =
      (ζ.onPlaces V z : ℂ)⁻¹ * (ofLevels Lv ζ).pointEval harch j x f := by
  suffices h : (ofLevels Lv ζ).pointEval harch j (Z.embedAt V j z * x) =
      (ζ.onPlaces V z : ℂ)⁻¹ • (ofLevels Lv ζ).pointEval harch j x from
    LinearMap.congr_fun h f
  refine PiTensorProduct.ext (MultilinearMap.ext fun g => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, smul_eq_mul,
    pointEval_tprod]
  rw [prod_blocks, prod_blocks]
  have h0 : (ofLevels Lv ζ).block harch j (Z.embedAt V j z * x) ⟨none, none_mem_blocks V⟩
      (g ⟨none, none_mem_blocks V⟩) =
      (∏ w, ((ζ.localCharacter (Sum.inl w) (z ⟨Sum.inl w, harch w⟩))⁻¹ : ℂˣ).val) *
        (ofLevels Lv ζ).block harch j x ⟨none, none_mem_blocks V⟩ (g ⟨none, none_mem_blocks V⟩) :=
    (g ⟨none, none_mem_blocks V⟩ fun w => j ⟨Sum.inl w, harch w⟩).property.2.2.1
      (fun w => z ⟨Sum.inl w, harch w⟩) (fun w => x ⟨Sum.inl w, harch w⟩)
  have hp : ∀ p : ↥V.toRight,
      (ofLevels Lv ζ).block harch j (Z.embedAt V j z * x)
        ⟨some p.1, (some_mem_blocks V p.1).mpr (Finset.mem_toRight.mp p.2)⟩
        (g ⟨some p.1, (some_mem_blocks V p.1).mpr (Finset.mem_toRight.mp p.2)⟩) =
      ((ζ.localCharacter (Sum.inr p.1) (z ⟨Sum.inr p.1, Finset.mem_toRight.mp p.2⟩))⁻¹ : ℂˣ).val *
        (ofLevels Lv ζ).block harch j x ⟨some p.1, (some_mem_blocks V p.1).mpr (Finset.mem_toRight.mp p.2)⟩
          (g ⟨some p.1, (some_mem_blocks V p.1).mpr (Finset.mem_toRight.mp p.2)⟩) := fun p =>
    LocalTestData.eval_central _ _ _ _ _
  have hc : (ζ.onPlaces V z : ℂ)⁻¹ =
      (∏ w, ((ζ.localCharacter (Sum.inl w) (z ⟨Sum.inl w, harch w⟩))⁻¹ : ℂˣ).val) *
        ∏ p : ↥V.toRight,
          ((ζ.localCharacter (Sum.inr p.1) (z ⟨Sum.inr p.1, Finset.mem_toRight.mp p.2⟩))⁻¹ : ℂˣ).val := by
    rw [← Units.val_inv_eq_inv_val]
    change ((∏ v : ↥V, ζ.localCharacter v.val (z v))⁻¹ : ℂˣ).val = _
    rw [← Finset.prod_inv_distrib, Units.coe_prod,
      prod_places harch (fun v : ↥V => ((ζ.localCharacter v.val (z v))⁻¹ : ℂˣ).val)]
  rw [h0, Finset.prod_congr rfl (fun p _ => hp p), Finset.prod_mul_distrib, hc]
  ring

/-- An elementary tensor is two-sided finite under archimedean compact subgroups
whose coordinates lie in the levels. -/
theorem finiteType_tprod {Z : GlobalCentralTorus G} (Lv : TransferLevels G) (ζ : Z.Character)
    (K : GeometricTests.ArchCompact Z V) (hK : ArchCompatible harch Lv K)
    (f : ∀ b : ↥(blocks V), (Lv.tests ζ).Local b.val) :
    K.FiniteType ((ofLevels Lv ζ).geometric harch Z (PiTensorProduct.tprod ℂ f)) := by
  rw [K.finiteType_iff]
  intro j
  let lab : (Lv.tests ζ).infinite.Label := fun w => j ⟨Sum.inl w, harch w⟩
  obtain ⟨W, hW, hw⟩ := (f ⟨none, none_mem_blocks V⟩ lab).property.2.1
  let fin : Z.domain V j → ℂ := fun x => ∏ p : ↥V.toRight,
    (ofLevels Lv ζ).block harch j x.val ⟨some p.1, (some_mem_blocks V p.1).mpr
      (Finset.mem_toRight.mp p.2)⟩
      (f ⟨some p.1, (some_mem_blocks V p.1).mpr (Finset.mem_toRight.mp p.2)⟩)
  let arch : Z.domain V j → (Lv.tests ζ).infinite.Points lab :=
    fun x w => x.val ⟨Sum.inl w, harch w⟩
  let Φ : ((Lv.tests ζ).infinite.Points lab → ℂ) →ₗ[ℂ] (Z.domain V j → ℂ) :=
    { toFun := fun u x => u (arch x) * fin x
      map_add' := fun u u' => by funext x; simp [add_mul]
      map_smul' := fun r u => by funext x; simp [mul_assoc] }
  refine ⟨W.map Φ, ((Submodule.fg_iff_finiteDimensional W).mpr hW).map Φ, fun p => ?_⟩
  let a : ↥((Lv.tests ζ).infinite.level lab) :=
    ⟨fun w => p.1.val.val ⟨Sum.inl w, harch w⟩, fun w _ => hK j p.1 w⟩
  let b : ↥((Lv.tests ζ).infinite.level lab) :=
    ⟨fun w => p.2.val.val ⟨Sum.inl w, harch w⟩, fun w _ => hK j p.2 w⟩
  convert Submodule.mem_map_of_mem (f := Φ) (hw a b) using 1
  funext x
  rw [geometric_tprod, prod_blocks]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  have e : (p.1.val * x * p.2.val).val ⟨Sum.inr q.1, Finset.mem_toRight.mp q.2⟩ =
      x.val ⟨Sum.inr q.1, Finset.mem_toRight.mp q.2⟩ := by
    simp only [Subgroup.coe_mul, Pi.mul_apply, K.infinity j p.1 q.1, K.infinity j p.2 q.1,
      one_mul, mul_one]
  exact congrArg (fun y => (Lv.tests ζ (Sum.inr q.1)).eval _ y _) e

end LocalLabels

open LocalLabels

section Statements

variable (F) (G : GlobalKGroup F) (Z : GlobalCentralTorus G) (ζ : Z.Character)
  (Lv : TransferLevels G) (V : Finset (Place F))

/-- A realized elementary tensor is smooth on the height domain: near every point
it is a smooth function of finitely many archimedean matrix coefficients. -/
def SmoothStatement : Prop :=
  ∀ (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (f : ∀ b : ↥(blocks V), (Lv.tests ζ).Local b.val),
    GeometricTests.SmoothOnDomain Z V
      ((ofLevels Lv ζ).geometric harch Z (PiTensorProduct.tprod ℂ f))

/-- A realized elementary tensor has support in the central translates of one
compact subset of the height domain. -/
def CompactSupportStatement : Prop :=
  ∀ (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (_ : ∀ j z, Z.embedAt V j z ∈ Z.domain V j)
    (f : ∀ b : ↥(blocks V), (Lv.tests ζ).Local b.val),
    GeometricTests.CompactSupportMod Z V
      ((ofLevels Lv ζ).geometric harch Z (PiTensorProduct.tprod ℂ f))

/-- Every Hecke function on the height domain is realized by a tensor, for
archimedean compact subgroups compatible with the levels. -/
def LiftStatement : Prop :=
  ∀ (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (hZ : ∀ j z, Z.embedAt V j z ∈ Z.domain V j) (K : GeometricTests.ArchCompact Z V),
    ArchCompatible harch Lv K →
    (GeometricTests.hecke ζ V harch hZ K).space ≤
      LinearMap.range ((ofLevels Lv ζ).geometric harch Z)

end Statements

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
  {Lv : TransferLevels G} {V : Finset (Place F)}

/-- Realized tensors are Hecke functions on the height domain. -/
theorem geometric_mem (hs : SmoothStatement F G Z ζ Lv V) (hc : CompactSupportStatement F G Z ζ Lv V)
    (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (hZ : ∀ j z, Z.embedAt V j z ∈ Z.domain V j) (K : GeometricTests.ArchCompact Z V)
    (hK : ArchCompatible harch Lv K) (f : (Lv.tests ζ).At V) :
    (ofLevels Lv ζ).geometric harch Z f ∈ (GeometricTests.hecke ζ V harch hZ K).space := by
  induction f using PiTensorProduct.induction_on with
  | smul_tprod r g =>
    rw [map_smul]
    refine Submodule.smul_mem _ r ⟨fun j x z => ?_, hs harch g, hc harch hZ g,
      finiteType_tprod harch Lv ζ K hK g⟩
    exact pointEval_central harch Lv ζ j x.val z (PiTensorProduct.tprod ℂ g)
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

/-- The realization of tensors as Hecke functions on the height domain. -/
def toHecke (hs : SmoothStatement F G Z ζ Lv V) (hc : CompactSupportStatement F G Z ζ Lv V)
    (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (hZ : ∀ j z, Z.embedAt V j z ∈ Z.domain V j) (K : GeometricTests.ArchCompact Z V)
    (hK : ArchCompatible harch Lv K) :
    (Lv.tests ζ).At V →ₗ[ℂ] (GeometricTests.hecke ζ V harch hZ K).space :=
  ((ofLevels Lv ζ).geometric harch Z).codRestrict _ (geometric_mem hs hc harch hZ K hK)

theorem toHecke_apply (hs : SmoothStatement F G Z ζ Lv V)
    (hc : CompactSupportStatement F G Z ζ Lv V)
    (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (hZ : ∀ j z, Z.embedAt V j z ∈ Z.domain V j) (K : GeometricTests.ArchCompact Z V)
    (hK : ArchCompatible harch Lv K) (f : (Lv.tests ζ).At V) :
    (toHecke hs hc harch hZ K hK f).val = (ofLevels Lv ζ).geometric harch Z f := rfl

theorem toHecke_surjective (hs : SmoothStatement F G Z ζ Lv V)
    (hc : CompactSupportStatement F G Z ζ Lv V) (hl : LiftStatement F G Z ζ Lv V)
    (harch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (hZ : ∀ j z, Z.embedAt V j z ∈ Z.domain V j) (K : GeometricTests.ArchCompact Z V)
    (hK : ArchCompatible harch Lv K) : Function.Surjective (toHecke hs hc harch hZ K hK) := by
  intro g
  obtain ⟨f, hf⟩ := hl harch hZ K hK g.property
  exact ⟨f, Subtype.ext hf⟩
end Langlands.Stabilization.Ordinary.RealizedTests
