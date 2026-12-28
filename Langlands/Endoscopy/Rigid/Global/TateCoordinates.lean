import Langlands.Endoscopy.Rigid.Global.TateInduction
import Langlands.Endoscopy.Rigid.Global.TateFiniteInflationStatement
import Langlands.ClassFieldTheory.Global.IdeleTotalSection

/-! # Products of translates of a single local coordinate -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index.TateTower

open NumberField IsDedekindDomain Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

attribute [local instance] quotientIdeleAction localIdeleAction

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) {i j : Index F} (h : i ≤ j) (v : Place F)

local notation "E" => i.field
local notation "L" => j.field
local notation "P" => quotMap (And.left h)
local notation "Q" => j.level.Quot
local notation "U" => j.Above ι v
local notation "δ" => j.incl ι v
local notation "J" => IdeleGroup (𝓞 L) L
local notation "R" => aboveSet ι h v (i.liftPlace ι v)

variable [Algebra i.field j.field] [IsScalarTower F i.field j.field]
    [IsScalarTower i.field j.field (AlgebraicClosure F)]

/-- Each automorphism over the smaller field comes from the kernel of the projection. -/
theorem exists_kernel (σ : Gal(L/E)) : ∃ q : Q, P q = 1 ∧ j.galEquiv q = σ.restrictScalars F := by
  obtain ⟨q, hq⟩ := j.galEquiv.surjective (σ.restrictScalars F)
  refine ⟨q, ?_, hq⟩
  apply i.galEquiv.injective
  rw [← restrict h, hq, map_one]
  refine AlgEquiv.ext fun x => (algebraMap E L).injective ?_
  exact (AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) E x).trans (σ.commutes x)

omit [Algebra i.field j.field] [IsScalarTower F i.field j.field]
    [IsScalarTower i.field j.field (AlgebraicClosure F)] in
private theorem coset_iff (g : Gal(L/F)) (q : Q) (hg : j.galEquiv q = g) :
    q ∈ (δ).range ↔ g ∈ (j.toGal ι v).range := by
  subst g
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d, rfl⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, j.galEquiv.injective hd⟩

/-- The product identity tested on one coordinate. The pullback of that place
under a representative determines which factor can contribute. -/
theorem coordinate_product {X A : Type*} [CommMonoid A]
    (f : U → Q) (hf : ∀ b ∈ R, QuotientGroup.mk (f b) = b ∧ P (f b) = 1)
    (pull : Gal(L/F) → X → X) (w x : X)
    (hm : ∀ g k y, pull (g*k) y = pull k (pull g y))
    (hs : ∀ g, g ∈ (j.toGal ι v).range ↔ pull g w = w)
    (π : J →* A) (y : J) (a : IdeleGroup (𝓞 E) E)
    (hcover : π (ideleInclusion a) ≠ 1 → ∃ σ : Gal(L/E), pull (σ.restrictScalars F) x = w)
    (heq : ∀ g, pull g x = w → π (relativeIdeleAut F L g y) =
      π (relativeIdeleAut F L g (ideleInclusion a)))
    (hzero : ∀ g, pull g x ≠ w → π (relativeIdeleAut F L g y) = 1) :
    π (∏ b ∈ R, f b • y) = π (ideleInclusion a) := by
  classical
  rw [map_prod]
  by_cases ha : ∃ q : Q, P q = 1 ∧ pull (j.galEquiv q) x = w
  · obtain ⟨q, hq, hw⟩ := ha
    let b : U := QuotientGroup.mk q
    have hb : b ∈ R := by
      rw [mem_over, show b = QuotientGroup.mk q from rfl, project_mk, hq]
      rfl
    have key (c : U) (hc : c ∈ R) : b = c ↔ pull (j.galEquiv (f c)) x = w := by
      calc
        b = c ↔ (QuotientGroup.mk q : U) = QuotientGroup.mk (f c) := by rw [(hf c hc).1]
        _ ↔ q⁻¹ * f c ∈ (δ).range := QuotientGroup.eq
        _ ↔ pull (j.galEquiv (q⁻¹ * f c)) w = w := by
          rw [coset_iff ι v _ _ rfl, hs]
        _ ↔ _ := by
          rw [← hw, ← hm, ← map_mul, mul_inv_cancel_left, hw]
    rw [Finset.prod_eq_single_of_mem b hb]
    · change π (relativeIdeleAut F L (j.galEquiv (f b)) y) = _
      rw [heq _ ((key b hb).mp rfl)]
      change π (f b • ideleInclusion a) = _
      rw [← include_smul h, (hf b hb).2, one_smul]
    · exact fun c hc hne => hzero _ (mt (key c hc).mpr (Ne.symm hne))
  · have hx : π (ideleInclusion a) = 1 := by
      by_contra hne
      obtain ⟨σ, hσ⟩ := hcover hne
      obtain ⟨q, hq, hg⟩ := exists_kernel h σ
      exact ha ⟨q, hq, hg.symm ▸ hσ⟩
    rw [hx]
    exact Finset.prod_eq_one fun b hb => hzero _ fun he => ha ⟨f b, (hf b hb).2, he⟩


section Finite

variable (z : HeightOneSpectrum (𝓞 F))
local notation "w₁" => Subtype.val (i.finiteAbove ι z)
local notation "w₂" => Subtype.val (j.finiteAbove ι z)
local notation "V" => Sum.inr z

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
theorem finite_product (hw : (w₂).asIdeal.LiesOver (w₁).asIdeal)
    (f : j.Above ι V → Q)
    (hf : ∀ b ∈ aboveSet ι h V (i.liftPlace ι V), QuotientGroup.mk (f b) = b ∧ P (f b) = 1)
    (a : ((w₁).adicCompletion E)ˣ) :
    let x := IdeleGroup.ofAdicCompletion (𝓞 E) E w₁ a
    ∏ b ∈ aboveSet ι h V (i.liftPlace ι V), f b •
      IdeleGroup.ofAdicCompletion (𝓞 L) L w₂ (ideleCoordinate w₂ (ideleInclusion x)) =
        ideleInclusion x := by
  intro x
  let y := IdeleGroup.ofAdicCompletion (𝓞 L) L w₂ (ideleCoordinate w₂ (ideleInclusion x))
  apply idele_ext
  · have hmem : (∏ b ∈ aboveSet ι h V (i.liftPlace ι V), f b • y) ∈ ideleInfiniteTrivial := by
      refine Subgroup.prod_mem _ fun b _ => ?_
      exact relativeIdeleAut_mem_ideleInfiniteTrivial (j.galEquiv (f b)) (x := y) rfl
    refine ((mem_ideleInfiniteTrivial_iff _).mp hmem).trans ?_
    change 1 = infiniteAdeleMap (algebraMap E L) 1
    rw [map_one]
  · intro u
    refine coordinate_product ι h V f hf (fun g => finitePlaceEquiv g.toRingEquiv)
      w₂ u ?_ ?_ (ideleCoordinate u) y x ?_ ?_ ?_
    · intro g k t
      change finitePlaceEquiv (k.toRingEquiv.trans g.toRingEquiv) t = _
      rw [finitePlaceEquiv_trans]
      rfl
    · intro g
      rw [j.toGal_range ι z, mem_range_decompositionHom_iff]
    · intro hne
      have he : placeBelow E u = w₁ := by
        by_contra hne'
        apply hne
        rw [ideleCoordinate_ideleInclusion (placeBelow E u) u,
          show x = IdeleGroup.ofAdicCompletion (𝓞 E) E w₁ a from rfl,
          ideleCoordinate_ofAdicCompletion_of_ne hne', map_one]
      have : u.asIdeal.LiesOver (w₁).asIdeal := he ▸ liesOver_placeBelow E u
      have := IsGalois.tower_top_of_isGalois F E L
      obtain ⟨σ, hσ⟩ := exists_finitePlaceEquiv_eq w₁ u w₂
      exact ⟨σ, hσ⟩
    · intro g hg
      apply Units.ext
      rw [ideleCoordinate_relativeIdeleAut, ideleCoordinate_relativeIdeleAut]
      apply congrArg
      apply congrArg Units.val
      rw [hg]
      exact ideleCoordinate_ofAdicCompletion_self _ _
    · exact fun g hg => ideleCoordinate_relativeIdeleAut_ofAdicCompletion_of_ne w₂ u g hg _

set_option maxHeartbeats 700000 in
theorem finite_comparison (hfin : TateFiniteInflationStatement.{u}) : LocalComparison ι h V := by
  obtain ⟨hw, ht⟩ := hfin F ι i j h z
  refine ⟨fun d e => IdeleGroup.ofAdicCompletion (𝓞 L) L w₂
    (ideleCoordinate w₂ (ideleInclusion (i.tateFinite ι z (d,e)))), ?_, ht⟩
  intro f hf d e
  exact finite_product ι h z hw f hf
    (i.finiteFundamental ι z (i.finiteDecomposition ι z d, i.finiteDecomposition ι z e))

end Finite

end Langlands.Endoscopy.Rigid.Global.Index.TateTower
