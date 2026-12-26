import Langlands.Stabilization.Ordinary.RealizedLevelTarget
import Langlands.Stabilization.Geometric.UnramifiedProduct
import Langlands.Stabilization.Geometric.CentralHeightProof
import Langlands.Stabilization.Geometric.HeightInsertionProof
import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Langlands.Global.AdelicLocalModularComparison

/-! # Geometric enlargement by the units of ordinary transfer -/

noncomputable section
set_option autoImplicit false

open Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open Langlands.RestrictedTensor Langlands.GroupScheme CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Ordinary.RealizedTests

private theorem prod_split {α M : Type} [DecidableEq α] [CommMonoid M]
    {V W : Finset α} (h : V ⊆ W) (g : ↥W → M) :
    ∏ v, g v = (∏ v : ↥V, g ⟨v.val, h v.property⟩) *
      ∏ v : ↥(W \ V), g ⟨v.val, Finset.sdiff_subset v.property⟩ := by
  let e : ↥V ⊕ ↥(W \ V) ≃ ↥W :=
    { toFun := Sum.elim (fun v => ⟨v.val, h v.property⟩)
        (fun v => ⟨v.val, Finset.sdiff_subset v.property⟩)
      invFun := fun v => if hv : v.val ∈ V then .inl ⟨v.val, hv⟩ else
        .inr ⟨v.val, Finset.mem_sdiff.mpr ⟨v.property, hv⟩⟩
      left_inv := by
        rintro (v | v)
        · simp [v.property]
        · simp [(Finset.mem_sdiff.mp v.property).2]
      right_inv := by intro v; dsimp only; split_ifs <;> rfl }
  rw [← e.prod_comp, Fintype.prod_sum_type]
  rfl

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {V W : Finset (Place F)}

namespace LocalLabels

variable {B : PlaceTests F} (c : LocalLabels B G)

/-- Local unit value at a finite place. Infinite places contribute no factor. -/
def unitAt : ∀ (v : Place F) (j : (G.localGroup v).Index),
    ((G.localGroup v).component j).points → ℂ
  | .inl _, _, _ => 1
  | .inr p, j, x => (B (.inr p)).eval (c.label _ j) (c.point _ j x) (B.unit (some p))

/-- The unit function on the extra set of places. -/
def units (S : Finset (Place F)) (x : G.Points S) : ℂ :=
  ∏ v : ↥S, c.unitAt v.val (x.1 v) (x.2 v)

private def finiteFactor (x : G.Points V) (f : ∀ b : ↥(blocks V), B.Local b.val) :
    ↥V → ℂ
  | ⟨.inl _, _⟩ => 1
  | ⟨.inr p, hp⟩ => (B (.inr p)).eval (c.label _ (x.1 ⟨_, hp⟩)) (c.point _ _ (x.2 ⟨_, hp⟩))
      (f ⟨some p, (some_mem_blocks V p).mpr hp⟩)

private theorem points_tprod (hV : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (x : G.Points V) (f : ∀ b : ↥(blocks V), B.Local b.val) :
    c.points hV (PiTensorProduct.tprod ℂ f) x =
      c.joint hV x.1 x.2 (f ⟨none, none_mem_blocks V⟩) * ∏ v, c.finiteFactor x f v := by
  change c.pointEval hV x.1 x.2 (PiTensorProduct.tprod ℂ f) = _
  rw [pointEval_tprod, prod_blocks, prod_places hV (c.finiteFactor x f)]
  simp only [finiteFactor, Finset.prod_const_one, one_mul]
  rfl

/-- Before restriction to heights, transition evaluates as a product on disjoint
sets of places, leaving the joint archimedean block unchanged. -/
theorem points_transition [DecidableEq (Place F)] (h : V ⊆ W) (hV : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (f : B.At V) (x : G.Points W) :
    c.points (fun w => h (hV w)) (transition B.unit (blocks_mono h) f) x =
      c.points hV f (G.restrictPoints h x) * c.units (W \ V) (G.restrictPoints Finset.sdiff_subset x) := by
  induction f using PiTensorProduct.induction_on with
  | smul_tprod r g =>
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, transition_tprod, points_tprod]
    rw [prod_split h]
    have old : ∀ v : ↥V, c.finiteFactor x (extend B.unit g) ⟨v.val, h v.property⟩ =
        c.finiteFactor (G.restrictPoints h x) g v := by
      rintro ⟨_ | p, hp⟩
      · rfl
      · simp only [finiteFactor, extend, dite_eq_left ((some_mem_blocks V p).mpr hp)]
        rfl
    have added : ∀ v : ↥(W \ V),
        c.finiteFactor x (extend B.unit g) ⟨v.val, Finset.sdiff_subset v.property⟩ =
          c.unitAt v.val (x.1 ⟨v.val, Finset.sdiff_subset v.property⟩)
            (x.2 ⟨v.val, Finset.sdiff_subset v.property⟩) := by
      rintro ⟨w | p, hp⟩
      · rfl
      · have hn : some p ∉ blocks V := fun hb => (Finset.mem_sdiff.mp hp).2 ((some_mem_blocks V p).mp hb)
        simp only [finiteFactor, extend, dite_eq_right hn]
        rfl
    simp only [old, added, extend, dite_eq_left (none_mem_blocks V), mul_assoc]
    rfl
  | add a b ha hb =>
    simp only [map_add, Pi.add_apply, ha, hb, add_mul]

end LocalLabels

open AdelicGroupPoints

private theorem localHeight_one (Lv : TransferLevels G) (i : G.Index) (v : Place F)
    {y : ((G.localGroup v).component ((G.localization v).index i)).points}
    (hy : y ∈ Lv.K v ((G.localization v).index i)) : G.localHeight i v y = 1 := by
  let := (G.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component i).G.X.hom
  let := ((G.localGroup v).component ((G.localization v).index i)).pointTopology
  apply Multiplicative.toAdd.injective
  change characterLog F (G.component i).G (ofPlace F (G.component i).G v
    (((G.localization v).component i).toPlacePoints y)) = 0
  rw [characterLog_eq_zero_iff, mem_normOneSubgroup]
  intro χ
  rw [characterNorm_ofPlace]
  exact AdelicGroupPoints.localCharacterNorm_eq_one_of_mem_compact χ
    (K := (Lv.K v ((G.localization v).index i)).map ((G.localization v).component i).toPlacePoints)
    ((Lv.compact v _).image (ComponentLocalization.continuous_toPlacePoints _)) ⟨y, hy, rfl⟩

variable (Lv : TransferLevels G) (ζ : Z.Character)

open LocalLabels

/-- On a central translate of the product of the compact levels, the unit
has the value of the inverse central character. -/
theorem units_value (S : Finset (Place F))
    (hfin : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∉ S)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ S → (Lv.tests ζ).Good p)
    (j : G.Indices S) (k : G.ComponentPoints S j) (hk : ∀ v, k v ∈ Lv.K v.val (j v))
    (z : Z.Points S) :
    (ofLevels Lv ζ).units S ⟨j, k * Z.embedAt S j z⟩ = (ζ.onPlaces S z : ℂ)⁻¹ := by
  change (∏ v : ↥S, (ofLevels Lv ζ).unitAt v.val (j v) ((k * Z.embedAt S j z) v)) =
    ((∏ v : ↥S, ζ.localCharacter v.val (z v) : ℂˣ).val)⁻¹
  rw [← Units.val_inv_eq_inv_val, ← Finset.prod_inv_distrib, Units.coe_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rcases v with ⟨w | p, hp⟩
  · exact absurd hp (hfin w)
  · exact (Lv.tests ζ (.inr p)).unit_value ((Lv.tests ζ).unit_spec (hg p hp))
      (j ⟨_, hp⟩) (z ⟨_, hp⟩) (hk ⟨_, hp⟩)

/-- The added factors have central height wherever their product is nonzero.
There is no requirement that the added set contain any archimedean place. -/
theorem height_units (S : Finset (Place F))
    (hfin : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∉ S)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ S → (Lv.tests ζ).Good p)
    (i : G.Index) (y : G.ComponentPoints S (G.indices S i))
    (hu : (ofLevels Lv ζ).units S ⟨G.indices S i, y⟩ ≠ 0) :
    G.height S i y ∈ Z.heightImage i := by
  have hloc : ∀ v : ↥S, ∃ z : Z.LocalPoints v.val,
      (rationalPoints.map ((Z.localTorus v.val).embed (G.indices S i v)) z :
        ((G.localGroup v.val).component (G.indices S i v)).points) * y v ∈
        Lv.K v.val ((G.localization v.val).index i) := by
    intro v
    have hn : (ofLevels Lv ζ).unitAt v.val (G.indices S i v) (y v) ≠ 0 :=
      fun he => hu (Finset.prod_eq_zero (Finset.mem_univ v) he)
    rcases v with ⟨w | p, hp⟩
    · exact absurd hp (hfin w)
    · exact (((Lv.tests ζ).unit_spec (hg p hp)) ((G.localization (.inr p)).index i)).2 _ hn
  choose z hz using hloc
  have h1 : G.height S i (Z.embedAt S (G.indices S i) z * y) = 1 :=
    Finset.prod_eq_one fun v _ => localHeight_one Lv i v.val (hz v)
  have hm : G.height S i (Z.embedAt S (G.indices S i) z) ∈ Z.heightImage i :=
    ⟨Z.torusHeight S z, ((centralHeight Z).2.1 S i z).symm⟩
  rw [map_mul] at h1
  exact ((Z.heightImage i).mul_mem_cancel_left hm).mp (by rw [h1]; exact one_mem _)

variable [DecidableEq (Place F)]

/-- On the support of the extra unit the restriction lies in the old height domain. -/
theorem restrict_mem_of_units (h : V ⊆ W)
    (hV : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ W → Sum.inr p ∉ V → (Lv.tests ζ).Good p)
    (x : G.Points W) (hx : x.2 ∈ Z.domain W x.1)
    (hu : (ofLevels Lv ζ).units (W \ V) (G.restrictPoints Finset.sdiff_subset x) ≠ 0) :
    (G.restrictPoints h x).2 ∈ Z.domain V (G.restrictPoints h x).1 := by
  obtain ⟨j, y⟩ := x
  obtain ⟨i, rfl⟩ := G.onto W j
  change y ∈ Z.domain W (G.indices W i) at hx
  rw [Z.domain_indices_explicit W i (fun w => h (hV w))] at hx
  change (∏ v : ↥W, G.localHeight i v.val (y v)) ∈ Z.heightImage i at hx
  rw [prod_split h] at hx
  have hm := height_units Lv ζ (W \ V) (fun w hw => (Finset.mem_sdiff.mp hw).2 (hV w))
    (fun p hp => hg p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2) i
    (fun v => y ⟨v.val, Finset.sdiff_subset v.property⟩) hu
  change (fun v : ↥V => y ⟨v.val, h v.property⟩) ∈ Z.domain V (G.indices V i)
  rw [Z.domain_indices_explicit V i hV]
  exact ((Z.heightImage i).mul_mem_cancel_right hm).mp hx

/-- The formula for geometric enlargement, with the smaller function extended
by zero off its height domain, as in `GlobalCentralTorus.UnramifiedProduct.tensor_apply`. -/
def enlarge (h : V ⊆ W) (f : Z.Domain V → ℂ) (y : Z.Domain W) : ℂ :=
  let x := GeometricTests.forgetHeight Z W y
  (if hp : (G.restrictPoints h x).2 ∈ Z.domain V (G.restrictPoints h x).1 then
    f ⟨_, ⟨_, hp⟩⟩ else 0) * (ofLevels Lv ζ).units (W \ V) (G.restrictPoints Finset.sdiff_subset x)

/-- The restriction of the extended tensor to the larger height domain agrees
with geometric enlargement. -/
theorem geometric_transition (h : V ⊆ W)
    (hV : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ W → Sum.inr p ∉ V → (Lv.tests ζ).Good p)
    (f : (Lv.tests ζ).At V) :
    (ofLevels Lv ζ).geometric (fun w => h (hV w)) Z
      (transition (Lv.tests ζ).unit (blocks_mono h) f) =
        enlarge Lv ζ h ((ofLevels Lv ζ).geometric hV Z f) := by
  funext y
  rw [geometric_apply, points_transition]
  let x := GeometricTests.forgetHeight Z W y
  by_cases hu : (ofLevels Lv ζ).units (W \ V) (G.restrictPoints Finset.sdiff_subset x) = 0
  · unfold x at hu
    simp only [enlarge, hu, mul_zero]
  · have hp := restrict_mem_of_units Lv ζ h hV hg x y.2.property hu
    unfold x at hp
    simp only [enlarge, dite_eq_left hp]
    rfl

/-- For an unramified product taking this unit as an extra test, its tensor
operation gives the same enlarged function. -/
theorem enlarge_eq_tensor {TV : GeometricTests ζ V} {TW : GeometricTests ζ W}
    {DV : DistributionBasis ζ V TV} {DW : DistributionBasis ζ W TW}
    (P : GlobalCentralTorus.UnramifiedProduct DV DW)
    (f : TV.space) (u : P.tests) (hu : u.val = (ofLevels Lv ζ).units (W \ V)) :
    enlarge Lv ζ P.subset f.val = (P.tensor f u).val := by
  funext y
  rw [P.tensor_apply, hu]
  rfl

namespace TargetLevels

variable {S : Setting F} {d : S.Datum} {Z₀ : GlobalCentralTorus S.G}
  {R : Realization d} {ζ₀ : Z₀.Character} (T : TransferSetup R ζ₀)

/-- The same enlargement with the auxiliary levels and auxiliary character. -/
theorem geometric_transition (h : V ⊆ W)
    (hV : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (hg : ∀ p : FinitePlace F, Sum.inr p ∈ W → Sum.inr p ∉ V → T.target.Good p)
    (f : T.target.At V) :
    (target T).geometric (fun w => h (hV w)) T.central.torus
      (transition T.target.unit (blocks_mono h) f) =
        enlarge T.targetLevels T.targetCharacter h ((target T).geometric hV T.central.torus f) := by
  rw [geometric_toLevels, RealizedLevels.Target.toLevels_transition T h hg, geometric_toLevels]
  exact RealizedTests.geometric_transition T.targetLevels T.targetCharacter h hV
    (fun p hp hn => (RealizedLevels.Target.good_iff T p).mpr (hg p hp hn)) _

end TargetLevels

end Langlands.Stabilization.Ordinary.RealizedTests
