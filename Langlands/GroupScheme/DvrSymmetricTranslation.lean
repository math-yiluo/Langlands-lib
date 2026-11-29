import Langlands.GroupScheme.SymmetricTranslation
import Langlands.AlgebraicGeometry.SmoothDvrSectionDensity
import Langlands.AlgebraicGeometry.DvrSmoothening.Reduction

/-! # Symmetric translations by sections over a strictly Henselian DVR -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology
open Langlands.CommutativeAlgebra.HenselianSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme.SymmetricTranslation

variable {R : Type u} [CommRing R]

local notation "S" => Spec (CommRingCat.of R)

private theorem lifts_through_closedOpen_of_dense [IsLocalRing R] {k : Type u} [Field k]
    (G : GroupScheme S) (b : Spec (CommRingCat.of k) ⟶ S)
    (W U : G.X.left.Opens) (hU : FibreGenerizationDense G.X.hom (U : Set G.X.left))
    (x : G.X.left) (y : ((baseChange b).obj G).X.left) (hy : pullback.fst G.X.hom b y = x)
    (T : ((baseChange b).obj G).X.left.Opens)
    (P : Set (RationalPoint k ((baseChange b).obj G).X))
    (hT : (T : Set ((baseChange b).obj G).X.left).Nonempty)
    (hP : (T : Set ((baseChange b).obj G).X.left) ⊆ closure (⋃ p : P, Set.range p.1.left))
    (hLift : ∀ p ∈ P, ∃ σ : RationalPoint R G.X, σ.left (IsLocalRing.closedPoint R) ∈ W ∧
      p.left ≫ pullback.fst G.X.hom b = b ≫ σ.left) :
    ∃ σ : RationalPoint R G.X, σ.left (IsLocalRing.closedPoint R) ∈ W ∧
      (GrpObj.mulRight σ).hom.left x ∈ U ∧ (GrpObj.mulRight σ).inv.left x ∈ U := by
  let H := (baseChange b).obj G
  let q : H.X.left ⟶ G.X.left := pullback.fst G.X.hom b
  have hU' : FibreGenerizationDense H.X.hom ((q ⁻¹ᵁ U : H.X.left.Opens) : Set H.X.left) :=
    hU.preimage_of_isPullback (IsPullback.of_hasPullback G.X.hom b)
  obtain ⟨p, hp, _, hpos, hneg⟩ :=
    exists_symmetric_mulRight_of_dense H P T (q ⁻¹ᵁ U) hT hP hU' y
  obtain ⟨σ, hσ, hbase⟩ := hLift p hp
  have hr : q ((GrpObj.mulRight p).hom.left y) = (GrpObj.mulRight σ).hom.left (q y) :=
    congrArg (fun f : H.X.left ⟶ G.X.left ↦ f y) (mulRight_hom_fst b G σ p hbase)
  have hs : q ((GrpObj.mulRight p).inv.left y) = (GrpObj.mulRight σ).inv.left (q y) :=
    congrArg (fun f : H.X.left ⟶ G.X.left ↦ f y) (mulRight_inv_fst b G σ p hbase)
  change q ((GrpObj.mulRight p).hom.left y) ∈ U at hpos
  change q ((GrpObj.mulRight p).inv.left y) ∈ U at hneg
  have hy' : q y = x := hy
  exact ⟨σ, hσ, hy' ▸ hr ▸ hpos, hy' ▸ hs ▸ hneg⟩

private theorem exists_closedFibre_symmetric_mulRight [HenselianLocalRing R]
    (G : GroupScheme S) [Smooth G.X.hom] (k : Type u) [Field k] [Algebra R k]
    [IsSepClosed k] (hK : Function.Surjective (algebraMap R k))
    (hb : Spec.algebraMap R k (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint R)
    (W U : G.X.left.Opens)
    (hW : ∃ z ∈ W, G.X.hom z = IsLocalRing.closedPoint R)
    (hU : FibreGenerizationDense G.X.hom (U : Set G.X.left))
    (x : G.X.left) (hx : G.X.hom x = IsLocalRing.closedPoint R) :
    ∃ σ : RationalPoint R G.X, σ.left (IsLocalRing.closedPoint R) ∈ W ∧
      (GrpObj.mulRight σ).hom.left x ∈ U ∧ (GrpObj.mulRight σ).inv.left x ∈ U := by
  let b : Spec (CommRingCat.of k) ⟶ S := Spec.algebraMap R k
  let H := (baseChange b).obj G
  let q : H.X.left ⟶ G.X.left := pullback.fst G.X.hom b
  have : Smooth H.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom b))
  have hq (z : G.X.left) (hz : G.X.hom z = IsLocalRing.closedPoint R) :
      ∃ w, q w = z := by
    change z ∈ Set.range (pullback.fst G.X.hom b)
    rw [Scheme.Pullback.range_fst]
    exact ⟨IsLocalRing.closedPoint k, hb.trans hz.symm⟩
  obtain ⟨y, hy⟩ := hq x hx
  obtain ⟨z, hzW, hz⟩ := hW
  obtain ⟨z', hz'⟩ := hq z hz
  let T := q ⁻¹ᵁ W
  let P : Set (RationalPoint k H.X) := {p | p.left (IsLocalRing.closedPoint k) ∈ T}
  have hT : (T : Set H.X.left).Nonempty := ⟨z', by change q z' ∈ W; rwa [hz']⟩
  have hd := hasDenseRationalPoints_of_smooth_of_isSepClosed k H.X
  have hP : (T : Set H.X.left) ⊆ closure (⋃ p : P, Set.range p.1.left) := by
    intro w hw
    apply mem_closure_iff.mpr
    intro A hA hwA
    obtain ⟨v, hv, hvP⟩ := hd.inter_open_nonempty
      (A ∩ (T : Set H.X.left)) (hA.inter T.isOpen) ⟨w, hwA, hw⟩
    obtain ⟨a, u, rfl⟩ := Set.mem_iUnion.mp hvP
    have ha : a ∈ P := by
      change a.left (IsLocalRing.closedPoint k) ∈ T
      rw [← Subsingleton.elim (α := PrimeSpectrum k) u (IsLocalRing.closedPoint k)]
      exact hv.2
    exact ⟨a.left u, hv.1, Set.mem_iUnion.mpr ⟨⟨a, ha⟩, u, rfl⟩⟩
  apply lifts_through_closedOpen_of_dense G b W U hU x y hy T P hT hP
  intro p hp
  let s := baseChangeBasePointsEquiv b G p
  obtain ⟨a, ha, hba⟩ := exists_section_of_smooth_of_surjective hK G.X.hom s.left (Over.w s)
  have he := baseChangeBasePointsEquiv_left b G p
  refine ⟨Over.homMk a ha, ?_, he.symm.trans hba.symm⟩
  have h := congrArg (fun f : Spec (CommRingCat.of k) ⟶ G.X.left ↦
    f (IsLocalRing.closedPoint k)) (hba.trans he)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hb] at h
  change p.left (IsLocalRing.closedPoint k) ∈ q ⁻¹ᵁ W at hp
  change a (IsLocalRing.closedPoint R) ∈ W
  rwa [h]

private theorem exists_genericFibre_symmetric_mulRight [HenselianLocalRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (G : GroupScheme S) [Smooth G.X.hom] (k : Type u) [Field k] [Algebra R k]
    [IsFractionRing R k] (V W U : G.X.left.Opens)
    [IsIntegral V.toScheme] [NoetherianSpace V.toScheme]
    (hWV : W ≤ V) (hW : ∃ z ∈ W, G.X.hom z = IsLocalRing.closedPoint R)
    (hU : FibreGenerizationDense G.X.hom (U : Set G.X.left))
    (x : G.X.left) (hx : G.X.hom x = (⊥ : PrimeSpectrum R)) :
    ∃ σ : RationalPoint R G.X, σ.left (IsLocalRing.closedPoint R) ∈ W ∧
      (GrpObj.mulRight σ).hom.left x ∈ U ∧ (GrpObj.mulRight σ).inv.left x ∈ U := by
  let b : Spec (CommRingCat.of k) ⟶ S := Spec.algebraMap R k
  have : IsOpenImmersion b := isOpenImmersion_spec_fractionRing_of_dvr R k
  let H := (baseChange b).obj G
  let q : H.X.left ⟶ G.X.left := pullback.fst G.X.hom b
  have : IsOpenImmersion q := inferInstanceAs (IsOpenImmersion (pullback.fst G.X.hom b))
  have hb (t : Spec (CommRingCat.of k)) : b t = (⊥ : PrimeSpectrum R) :=
    PrimeSpectrum.ext (DvrSmoothening.specMap_algebraMap_fraction_apply k t)
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback G.X.hom b)
    x (IsLocalRing.closedPoint k) (hx.trans (hb _).symm)
  let T := q ⁻¹ᵁ V
  let P : Set (RationalPoint k H.X) :=
    {p | ∃ σ : RationalPoint R G.X, σ.left (IsLocalRing.closedPoint R) ∈ W ∧
      p.left ≫ q = b ≫ σ.left}
  have hW' : ∃ z ∈ V.ι ⁻¹ᵁ W, (V.ι ≫ G.X.hom) z = IsLocalRing.closedPoint R := by
    obtain ⟨z, hz, hzf⟩ := hW
    exact ⟨⟨z, hWV hz⟩, hz, hzf⟩
  have hnon (A : V.toScheme.Opens) (hA : (A : Set V.toScheme).Nonempty) :
      ∃ σ : RationalPoint R G.X, σ.left (IsLocalRing.closedPoint R) ∈ W ∧
        σ.left (⊥ : PrimeSpectrum R) ∈ V.ι ''ᵁ A := by
    obtain ⟨r, hr, hrA, hrW⟩ := exists_section_with_generic_and_closed_mem
      (V.ι ≫ G.X.hom) A (V.ι ⁻¹ᵁ W) hA hW'
    have h : (r ≫ V.ι) ≫ G.X.hom = 𝟙 S := (Category.assoc _ _ _).trans hr
    exact ⟨Over.homMk (r ≫ V.ι) h, hrW, ⟨_, hrA, rfl⟩⟩
  have hT : (T : Set H.X.left).Nonempty := by
    obtain ⟨σ, _, hσ⟩ := hnon ⊤ ⟨Nonempty.some inferInstance, trivial⟩
    let z := σ.left (⊥ : PrimeSpectrum R)
    have hz : G.X.hom z = (⊥ : PrimeSpectrum R) :=
      congrArg (fun f : S ⟶ S ↦ f (⊥ : PrimeSpectrum R)) (Over.w σ)
    obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback G.X.hom b)
      z (IsLocalRing.closedPoint k) (hz.trans (hb _).symm)
    refine ⟨w, ?_⟩
    change q w ∈ V
    rw [show q w = z from hw]
    exact (V.ι_image_le ⊤) hσ
  have hP : (T : Set H.X.left) ⊆ closure (⋃ p : P, Set.range p.1.left) := by
    intro z hz
    apply mem_closure_iff.mpr
    intro A hA hzA
    let A' : H.X.left.Opens := ⟨A, hA⟩
    let O := V.ι ⁻¹ᵁ (q ''ᵁ A')
    have hO : (O : Set V.toScheme).Nonempty := ⟨⟨q z, hz⟩, z, hzA, rfl⟩
    obtain ⟨σ, hσW, hσO⟩ := hnon O hO
    let s : Over.mk b ⟶ G.X :=
      Over.homMk (b ≫ σ.left) (by
        change (b ≫ σ.left) ≫ G.X.hom = b
        rw [Category.assoc, Over.w σ]
        exact Category.comp_id b)
    let p := (baseChangeBasePointsEquiv b G).symm s
    have hp : p.left ≫ q = b ≫ σ.left :=
      (baseChangeBasePointsEquiv_left b G p).symm.trans
        (congrArg Over.Hom.left ((baseChangeBasePointsEquiv b G).apply_symm_apply s))
    let t : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
    refine ⟨p.left t, ?_, Set.mem_iUnion.mpr ⟨⟨p, σ, hσW, hp⟩, t, rfl⟩⟩
    have he := congrArg (fun f : Spec (CommRingCat.of k) ⟶ G.X.left ↦ f t) hp
    change q (p.left t) = σ.left (b t) at he
    have hqA : q (p.left t) ∈ q ''ᵁ A' := by
      rw [he, hb]
      obtain ⟨v, hv, hvσ⟩ := hσO
      change V.ι v = σ.left (⊥ : PrimeSpectrum R) at hvσ
      exact hvσ ▸ hv
    have hpA : p.left t ∈ q ⁻¹ᵁ (q ''ᵁ A') := hqA
    rw [q.preimage_image_eq] at hpA
    exact hpA
  exact lifts_through_closedOpen_of_dense G b W U hU x y hy T P hT hP (fun _ hp ↦ hp)

/-- For either fibre of a strictly Henselian DVR, one section and its inverse can
move a point into a fibre-dense open. The section may be chosen through a given
open in the closed fibre of an integral open of the total group. -/
theorem exists_dvr_symmetric_mulRight [HenselianLocalRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (G : GroupScheme S) [Smooth G.X.hom] (V W U : G.X.left.Opens)
    [IsIntegral V.toScheme] [NoetherianSpace V.toScheme]
    (hWV : W ≤ V) (hW : ∃ z ∈ W, G.X.hom z = IsLocalRing.closedPoint R)
    (hU : FibreGenerizationDense G.X.hom (U : Set G.X.left))
    (x : G.X.left) :
    ∃ σ : RationalPoint R G.X, Set.range σ.left ⊆ V ∧
      σ.left (IsLocalRing.closedPoint R) ∈ W ∧
      (GrpObj.mulRight σ).hom.left x ∈ U ∧ (GrpObj.mulRight σ).inv.left x ∈ U := by
  have h : ∃ σ : RationalPoint R G.X, σ.left (IsLocalRing.closedPoint R) ∈ W ∧
      (GrpObj.mulRight σ).hom.left x ∈ U ∧ (GrpObj.mulRight σ).inv.left x ∈ U := by
    rcases SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R (G.X.hom x) with hx | hx
    · exact exists_genericFibre_symmetric_mulRight G (FractionRing R) V W U hWV hW hU x hx
    · let k := IsLocalRing.ResidueField R
      have hb : Spec.algebraMap R k (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint R := by
        rw [show IsLocalRing.closedPoint k = (⟨⊥, inferInstance⟩ : PrimeSpectrum k) from
          Subsingleton.elim _ _]
        apply PrimeSpectrum.ext
        exact IsLocalRing.ker_residue (R := R)
      exact exists_closedFibre_symmetric_mulRight G k (IsLocalRing.residue_surjective (R := R))
        hb W U hW hU x hx
  obtain ⟨σ, hσW, hσU, hσU'⟩ := h
  refine ⟨σ, ?_, hσW, hσU, hσU'⟩
  rintro _ ⟨z, rfl⟩
  have hs : σ.left z ⤳ σ.left (IsLocalRing.closedPoint R) :=
    (IsLocalRing.specializes_closedPoint (R := R) z).map σ.left.continuous
  exact hs.mem_open V.isOpen (hWV hσW)

/-- A section constrained on the closed fibre gives symmetric translates through
every point of the total group. -/
def DvrSymmetricTranslationStatement : Prop :=
  ∀ (R : Type u) [CommRing R] [HenselianLocalRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (G : GroupScheme (Spec (CommRingCat.of R))) [Smooth G.X.hom] (V W U : G.X.left.Opens)
    [IsIntegral V.toScheme] [NoetherianSpace V.toScheme],
    W ≤ V → (∃ z ∈ W, G.X.hom z = IsLocalRing.closedPoint R) →
    FibreGenerizationDense G.X.hom (U : Set G.X.left) →
    ∀ x : G.X.left, ∃ σ : RationalPoint R G.X, Set.range σ.left ⊆ V ∧
      σ.left (IsLocalRing.closedPoint R) ∈ W ∧
      (GrpObj.mulRight σ).hom.left x ∈ U ∧ (GrpObj.mulRight σ).inv.left x ∈ U

theorem dvrSymmetricTranslation : DvrSymmetricTranslationStatement.{u} := by
  intro R _ _ _ _ _ G _ V W U _ _
  exact exists_dvr_symmetric_mulRight G V W U

end Langlands.GroupScheme.SymmetricTranslation
