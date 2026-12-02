import Langlands.BruhatTits.SpecialCompact.LeviSpecialPoint
import Langlands.Geometry.Building.CentralIsogenyTranslation
import Langlands.Geometry.Building.ChamberPositiveCollection
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.Geometry.Building.IntegerAffineRootFibreInfinitude
import Langlands.Geometry.Building.MaximalUnramifiedUniformizer
import Langlands.Geometry.Building.MaximalUnramifiedBuildingData
import Langlands.Geometry.Building.KPRootFixerPlus
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # The linear part and root depths of an equivariant apartment map -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (BG : IntegerValuationBuildingData v G) (BH : IntegerValuationBuildingData v H)
  (c : G ⟶ H) (h : rationalPoints H) (f : BG.S ⟶ BH.S)
  (a : BG.Apartment →ᵃ[ℝ] BH.Apartment)
  (htor : CommGroupScheme.groupHom f ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ c)
  (emb : BG.ReducedBuilding → BH.ReducedBuilding)
  (he : ∀ g x, emb (g • x) = rationalPoints.map c g • emb x)
  (ha : ∀ x, emb (BG.apartmentMap x) = h • BH.apartmentMap (a x))

include htor in
private theorem map_cocharacterCentralizerPoint_mul
    (ν : cocharacterLattice BG.S) (π : kˣ) :
    rationalPoints.map c (rationalPoints.map BG.centralizer.j
        (BG.cocharacterCentralizerPoint ν π)) * h =
      h * rationalPoints.map BH.centralizer.j (BH.cocharacterCentralizerPoint (ν ≫ f) π) := by
  have hl : rationalPoints.map c (rationalPoints.map BG.centralizer.j
      (BG.cocharacterCentralizerPoint ν π)) =
      rationalPoints.map (BG.i ≫ c) (CocharacterUniformizer.cocharacterPoints k BG.S ν π) := by
    conv_rhs => rw [← BG.centralizer.comp_eq]
    simp only [cocharacterCentralizerPoint, rationalPoints.map_apply, Grp.comp_hom_hom,
      Category.assoc]
  have hr : rationalPoints.map (H.innerIso h).hom (rationalPoints.map BH.centralizer.j
      (BH.cocharacterCentralizerPoint (ν ≫ f) π)) =
      rationalPoints.map (CommGroupScheme.groupHom f ≫ BH.i ≫ (H.innerIso h).hom)
        (CocharacterUniformizer.cocharacterPoints k BG.S ν π) := by
    conv_rhs => rw [← BH.centralizer.comp_eq]
    simp only [cocharacterCentralizerPoint, CocharacterUniformizer.cocharacterPoints,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, rationalPoints.map_apply,
      Grp.comp_hom_hom, Category.assoc]
    rfl
  rw [← htor, ← hr, rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hl
  rw [hl, inv_mul_cancel_right]

include htor he ha in
private theorem equivariantApartment_map_neg_one_tmul_vadd
    (π : kˣ) (hπ : IntegerValuation.order v π = 1)
    (ν : cocharacterLattice BG.S) (x : BG.Apartment) :
    a ((Submodule.Quotient.mk ((-1 : ℝ) ⊗ₜ[ℤ] ν) : TranslationSpace BG.i) +ᵥ x) =
      (Submodule.Quotient.mk ((-1 : ℝ) ⊗ₜ[ℤ] (ν ≫ f)) : TranslationSpace BH.i) +ᵥ a x := by
  let zG := BG.cocharacterCentralizerPoint ν π
  let zH := BH.cocharacterCentralizerPoint (ν ≫ f) π
  have hG := BG.centralizer_smul_apartmentMap zG x
  have hH := BH.centralizer_smul_apartmentMap zH (a x)
  rw [show (BG.translation zG).toAdd = (-1 : ℝ) ⊗ₜ[ℤ] ν by
    rw [BG.translation_cocharacterCentralizerPoint, hπ]] at hG
  rw [show (BH.translation zH).toAdd = (-1 : ℝ) ⊗ₜ[ℤ] (ν ≫ f) by
    rw [BH.translation_cocharacterCentralizerPoint, hπ]] at hH
  have hmap := he (rationalPoints.map BG.centralizer.j zG) (BG.apartmentMap x)
  rw [hG, ha, ha, ← mul_smul, map_cocharacterCentralizerPoint_mul BG BH c h f htor ν π,
    mul_smul, hH] at hmap
  exact BH.apartment.apartmentMap_injective BH.isConnectedReductive BH.isMaximalSplitTorus
    (smul_left_cancel h hmap)

include htor he ha in
/-- Equivariance determines the linear part in any supplied affine chart
with a compatible torus map. -/
theorem equivariantApartment_linear
    (hπ : ∃ π : kˣ, IntegerValuation.order v π = 1) :
    a.linear.comp (rootAnnihilator BG.i).mkQ =
      (rootAnnihilator BH.i).mkQ.comp (cocharacterMapReal f) := by
  obtain ⟨π, hπ⟩ := hπ
  let x : BG.Apartment := Classical.arbitrary _
  have hgen (ν : cocharacterLattice BG.S) :
      (a.linear.comp (rootAnnihilator BG.i).mkQ) ((-1 : ℝ) ⊗ₜ[ℤ] ν) =
        ((rootAnnihilator BH.i).mkQ.comp (cocharacterMapReal f)) ((-1 : ℝ) ⊗ₜ[ℤ] ν) := by
    have hmap := equivariantApartment_map_neg_one_tmul_vadd BG BH c h f a htor emb he ha π hπ ν x
    rw [AffineMap.map_vadd] at hmap
    exact vadd_right_cancel (a x) hmap
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul r ν =>
    have hr : r ⊗ₜ[ℤ] ν = (-r) • ((-1 : ℝ) ⊗ₜ[ℤ] ν) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, neg_mul_neg, mul_one]
    rw [hr, map_smul, map_smul, hgen]
  | add v w hv hw => rw [map_add, map_add, hv, hw]

end IntegerValuationBuildingData

namespace MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (BG : BuildingData F G) (BH : BuildingData F H)
  (f : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment)

/-- The derivative of an upper root along the affine apartment map is its
actual character restriction, whenever the restriction is a root. -/
theorem rootForm_eq_of_apartment_linear
    (ha : a.linear.comp (rootAnnihilator BG.i).mkQ =
      (rootAnnihilator BH.i).mkQ.comp (cocharacterMapReal f))
    (b : relativeRoots BH.i) (hb : f ≫ b.val ∈ relativeRoots BG.i)
    (w : TranslationSpace BG.i) :
    rootForm BH.i b (a.linear w) = rootForm BG.i ⟨f ≫ b.val, hb⟩ w := by
  refine Submodule.Quotient.induction_on _ w fun z => ?_
  have hz := DFunLike.congr_fun ha z
  change a.linear (Submodule.Quotient.mk z) = Submodule.Quotient.mk (cocharacterMapReal f z) at hz
  rw [hz, rootForm_mk, rootForm_mk, eval_cocharacterMapReal]

/-- If every upper relative root restricts to a lower relative root, the same
translation makes the lower depth `r` and the depth `m * r` of every upper root
restricting to `m • α` into depth zero, for both ordinary and strict
filtrations. -/
theorem exists_rootDepth_translate_to_zero
    (ha : a.linear.comp (rootAnnihilator BG.i).mkQ =
      (rootAnnihilator BH.i).mkQ.comp (cocharacterMapReal f))
    (hroots : ∀ b ∈ relativeRoots BH.i, f ≫ b ∈ relativeRoots BG.i)
    (x : BG.Apartment) (α : relativeRoots BG.i) (r : ℝ) :
    ∃ y : BG.Apartment,
      BG.apartment.filtration y α 0 = BG.apartment.filtration x α r ∧
      BG.apartment.filtrationPlus y α 0 = BG.apartment.filtrationPlus x α r ∧
      ∀ (b : relativeRoots BH.i) (m : ℕ), f ≫ b.val = m • α.val →
        BH.apartment.filtration (a y) b 0 = BH.apartment.filtration (a x) b (m * r) ∧
        BH.apartment.filtrationPlus (a y) b 0 = BH.apartment.filtrationPlus (a x) b (m * r) := by
  have hnonzero := Langlands.BruhatTits.SpecialCompact.rootForm_ne_zero_of_split
    BG.isMaximalSplitTorus.isSplitSubtorus.1 BG.i α
  obtain ⟨w, hw⟩ : ∃ w, rootForm BG.i α w ≠ 0 := by
    by_contra! h
    exact hnonzero (LinearMap.ext h)
  let z : TranslationSpace BG.i := (-r / rootForm BG.i α w) • w
  have hz : rootForm BG.i α z = -r := by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  refine ⟨z +ᵥ x, ?_, ?_, fun b m hb => ?_⟩
  · rw [BG.apartment.filtration_vadd, hz, zero_sub, neg_neg]
  · rw [BG.apartment.filtrationPlus_vadd, hz, zero_sub, neg_neg]
  · have hbz := rootForm_eq_of_apartment_linear BG BH f a ha b (hroots b b.property) z
    have hbm : m • α.val ∈ relativeRoots BG.i := hb ▸ hroots b b.property
    have hb' : (⟨f ≫ b.val, hroots b b.property⟩ : relativeRoots BG.i) = ⟨_, hbm⟩ :=
      Subtype.ext hb
    rw [hb', rootForm_nsmul α.property m hbm, LinearMap.smul_apply, hz, smul_eq_mul, mul_neg] at hbz
    rw [AffineMap.map_vadd, BH.apartment.filtration_vadd, BH.apartment.filtrationPlus_vadd,
      hbz, zero_sub, neg_neg]
    exact ⟨rfl, rfl⟩

/-- The linear-part consequence used for weighted depth comparison in
fixed-point descent over the maximal unramified field. -/
def EquivariantApartmentLinearPartStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (BG : BuildingData F G) (BH : BuildingData F H)
    (c : G ⟶ H) (h : rationalPoints H) (f : BG.S ⟶ BH.S)
    (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
    CommGroupScheme.groupHom f ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ c →
    ∀ emb : BG.ReducedBuilding → BH.ReducedBuilding,
      (∀ g x, emb (g • x) = rationalPoints.map c g • emb x) →
      (∀ x, emb (BG.apartmentMap x) = h • BH.apartmentMap (a x)) →
      a.linear.comp (rootAnnihilator BG.i).mkQ =
        (rootAnnihilator BH.i).mkQ.comp (cocharacterMapReal f)

theorem equivariantApartmentLinearPart : EquivariantApartmentLinearPartStatement.{u} := by
  intro F _ _ _ _ G H _ _ BG BH c h f a htor emb he ha
  exact BG.equivariantApartment_linear BH c h f a htor emb he ha (exists_order_eq_one F)

end MaximalUnramified

end Langlands.Geometry.Building
