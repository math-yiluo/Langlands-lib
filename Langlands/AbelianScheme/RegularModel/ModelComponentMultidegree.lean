import Langlands.AbelianScheme.RegularModel.IntegralCurveDegree
import Langlands.AbelianScheme.RegularModel.ModelVerticalCartier
import WeilConjectures.AlgebraicGeometry.Curve.DivisorIdealSheaf

/-! # The degrees and Picard classes of vertical divisors -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TopologicalSpace
open scoped BigOperators AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

section CartierClasses

variable {X : Scheme.{u}}

/-- The Picard class of the dual of an invertible ideal sheaf. -/
def dualIdealPic (J : X.IdealSheafData) (hJ : J.IsInvertible) : X.Pic :=
  let : J.toModulesᵛ.IsInvertible := hJ.isInvertible_dual_toModules
  Scheme.Pic.ofIsInvertible J.toModulesᵛ

/-- Equal invertible ideals define the same dual class. -/
theorem dualIdealPic_congr {I J : X.IdealSheafData} (h : I = J)
    (hI : I.IsInvertible) (hJ : J.IsInvertible) :
    dualIdealPic I hI = dualIdealPic J hJ := by
  subst J
  rfl

/-- The dual of the unit ideal sheaf has trivial Picard class. -/
theorem dualIdealPic_one :
    dualIdealPic (1 : X.IdealSheafData)
      (Scheme.IdealSheafData.one_eq_top ▸ Scheme.IdealSheafData.isInvertible_top) = 1 := by
  let U := Scheme.Modules.unit X
  have : SheafOfModules.IsInvertible.{u, u, u} U :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u} (R := X.ringCatSheaf)
  let φ := 𝟙 U
  have h : φ.zeroLocus = 1 := by
    apply Scheme.IdealSheafData.ext
    funext V
    rw [φ.ideal_zeroLocus V (Scheme.Modules.isFreeGenerator_one V.1)
      (Scheme.Modules.isFreeGenerator_one V.1) (b := 1) (by simp [φ]; exact (one_smul _ _).symm),
      Ideal.span_singleton_one, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.ideal_top]
    rfl
  let hI : (1 : X.IdealSheafData).IsInvertible :=
    Scheme.IdealSheafData.one_eq_top ▸ Scheme.IdealSheafData.isInvertible_top
  obtain ⟨e⟩ := φ.nonempty_iso_dual_toModules_tensorObj (h.symm ▸ hI)
  let : (1 : X.IdealSheafData).toModulesᵛ.IsInvertible := hI.isInvertible_dual_toModules
  change Scheme.Pic.ofIsInvertible (1 : X.IdealSheafData).toModulesᵛ = 1
  rw [Scheme.Pic.one_def]
  apply Scheme.Pic.ofIsInvertible_eq_of_iso
  exact eqToIso (congrArg (fun J : X.IdealSheafData ↦ J.toModulesᵛ) h.symm) ≪≫
    (e ≪≫ ρ_ _).symm

/-- The sum of effective Cartier divisors has the product Picard class. -/
theorem dualIdealPic_mul {I J : X.IdealSheafData} (hI : I.IsInvertible) (hJ : J.IsInvertible) :
    dualIdealPic (I * J) (hI.mul hJ) = dualIdealPic I hI * dualIdealPic J hJ := by
  let : I.toModules.IsInvertible := hI.isInvertible_toModules
  let : J.toModules.IsInvertible := hJ.isInvertible_toModules
  let : (I * J).toModules.IsInvertible := (hI.mul hJ).isInvertible_toModules
  obtain ⟨e⟩ := hI.nonempty_toModules_iso_dual_tensorObj_mul hJ
  have h := Scheme.Pic.ofIsInvertible_eq_of_iso e
  rw [Scheme.Pic.ofIsInvertible_tensorObj, Scheme.Pic.ofIsInvertible_dual] at h
  have hh : Scheme.Pic.ofIsInvertible (I * J).toModules =
      Scheme.Pic.ofIsInvertible J.toModules * Scheme.Pic.ofIsInvertible I.toModules := by
    rw [h, ← mul_assoc, mul_inv_cancel, one_mul]
  simp only [dualIdealPic, Scheme.Pic.ofIsInvertible_dual, hh, mul_inv_rev]

/-- Taking the dual ideal class converts a natural power into the same Picard
power. -/
theorem dualIdealPic_pow {J : X.IdealSheafData} (hJ : J.IsInvertible) (n : ℕ) :
    dualIdealPic (J ^ n) (hJ.pow n) = dualIdealPic J hJ ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using dualIdealPic_one (X := X)
  | succ n ih =>
    simp only [pow_succ, ih, dualIdealPic_mul (hJ.pow n) hJ]

/-- The Picard class of a finite product of Cartier ideals is the product of
their dual classes. -/
theorem dualIdealPic_prod {V : Type v} (s : Finset V) (J : V → X.IdealSheafData)
    (hJ : ∀ j, (J j).IsInvertible) :
    let h : (∏ j ∈ s, J j).IsInvertible := Finset.prod_induction _
      (fun I : X.IdealSheafData ↦ I.IsInvertible) (fun _ _ hI hJ ↦ hI.mul hJ)
      (Scheme.IdealSheafData.one_eq_top ▸ Scheme.IdealSheafData.isInvertible_top)
      (fun j _ ↦ hJ j)
    dualIdealPic (∏ j ∈ s, J j) h = ∏ j ∈ s, dualIdealPic (J j) (hJ j) := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using dualIdealPic_one (X := X)
  | insert j s hjs ih =>
    simp only [Finset.prod_insert hjs]
    rw [← ih]
    exact dualIdealPic_mul _ _

end CartierClasses

section Degrees

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
  (x : X ⟶ Spec (.of R)) [IsProper x] (s : ModelComponentIndex x)

local notation "C" => modelComponent x s
local notation "p" => modelComponentHom x s
local notation "k" => IsLocalRing.ResidueField R

omit [IsProper x] in
private theorem componentPicDegree_one : (p).picDegree 1 = 0 := by
  let : (C).Over (Spec (.of k)) := ⟨p⟩
  change ((fromSkeleton (C).Modules).obj (1 : (C).Pic).val).degree k = _
  rw [Scheme.Modules.degree_congr k Scheme.Pic.oneIso]
  exact sub_self _

private theorem componentPicDegree_mul (hD : topologicalKrullDim C ≤ 1) (a b : (C).Pic) :
    (p).picDegree (a * b) = (p).picDegree a + (p).picDegree b := by
  let : IsIntegral C := isIntegral_modelComponent x s
  exact (integralCurvePicDegree p hD).map_add (Additive.ofMul a) (Additive.ofMul b)

private theorem constantDegree_dvd_componentPicDegree (L : (C).Pic) :
    (modelComponentConstantDegree x s : ℤ) ∣ (p).picDegree L := by
  rw [Scheme.Hom.picDegree_eq]
  exact modelComponentConstantDegree_dvd_degree x s _

/-- The degree homomorphism on the Picard group of an integral component. -/
def modelComponentPicDegreeHom (hD : topologicalKrullDim C ≤ 1) : Additive (C).Pic →+ ℤ :=
  let : IsIntegral C := isIntegral_modelComponent x s
  integralCurvePicDegree p hD

/-- The multidegree on the model, with the degree on each component divided by
its constant-field degree. -/
def modelNormalizedMultidegree {V : Type v} (e : V ≃ ModelComponentIndex x)
    (hD : ∀ t, topologicalKrullDim (modelComponent x t) ≤ 1) :
    Additive X.Pic →+ (V → ℤ) where
  toFun L j := (modelComponentHom x (e j)).picDegree
    (Scheme.Pic.mapHom (modelComponentι x (e j)) L.toMul) / modelComponentConstantDegree x (e j)
  map_zero' := funext fun j ↦ by
    change (modelComponentHom x (e j)).picDegree
      (Scheme.Pic.mapHom (modelComponentι x (e j)) 1) / _ = 0
    rw [map_one, componentPicDegree_one, Int.zero_ediv]
  map_add' L M := funext fun j ↦ by
    let Q := modelComponent x (e j)
    let p' := modelComponentHom x (e j)
    let f := Scheme.Pic.mapHom (modelComponentι x (e j))
    let w : ℤ := modelComponentConstantDegree x (e j)
    change p'.picDegree (f (L.toMul * M.toMul)) / w = p'.picDegree (f L.toMul) / w + p'.picDegree (f M.toMul) / w
    rw [map_mul, componentPicDegree_mul x (e j) (hD (e j))]
    obtain ⟨a, ha⟩ := constantDegree_dvd_componentPicDegree x (e j) (f L.toMul)
    obtain ⟨b, hb⟩ := constantDegree_dvd_componentPicDegree x (e j) (f M.toMul)
    have hw : w ≠ 0 := Int.natCast_ne_zero.mpr (modelComponentConstantDegree_pos x (e j)).ne'
    change p'.picDegree (f L.toMul) = w * a at ha
    change p'.picDegree (f M.toMul) = w * b at hb
    rw [ha, hb, ← mul_add, Int.mul_ediv_cancel_left _ hw,
      Int.mul_ediv_cancel_left _ hw, Int.mul_ediv_cancel_left _ hw]

omit [IsProper x] in
/-- The degree of the component divisor class on another component is its
intersection number, by the definition using the restricted dual ideal. -/
theorem picDegree_map_dualIdealPic_eq_intersection
    (t : ModelComponentIndex x) (hI : (modelComponentι x t).ker.IsInvertible) :
    (p).picDegree (Scheme.Pic.mapHom (modelComponentι x s)
      (dualIdealPic (modelComponentι x t).ker hI)) = modelComponentIntersection x s t := by
  let : (C).Over (Spec (.of k)) := ⟨p⟩
  let M := (modelComponentι x t).ker.toModulesᵛ
  let : M.IsInvertible := hI.isInvertible_dual_toModules
  change ((fromSkeleton (C).Modules).obj (Scheme.Pic.map (modelComponentι x s)
    (Scheme.Pic.ofIsInvertible M)).val).degree k = _
  exact Scheme.Modules.degree_congr k (fromSkeletonToSkeletonIso _ ≪≫
    (Scheme.Modules.pullback (modelComponentι x s)).mapIso (Scheme.Pic.ofIsInvertibleIso M))

end Degrees

section Vertical

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
  (x : X ⟶ Spec (.of R)) {V : Type v} [Fintype V] (e : V ≃ ModelComponentIndex x)
  (hI : ∀ t, (modelComponentι x t).ker.IsInvertible)

/-- The homomorphism from vertical divisors to Picard classes sends each
component to the class of its dual ideal. -/
def modelVerticalClass : (V → ℤ) →+ Additive X.Pic where
  toFun a := ∑ j, a j • Additive.ofMul
    (dualIdealPic (modelComponentι x (e j)).ker (hI (e j)))
  map_zero' := by simp
  map_add' a b := by
    change (∑ j, (a j + b j) • _) = _
    simp only [add_zsmul, Finset.sum_add_distrib]

/-- The multidegree of a vertical class is multiplication by the
row-normalized intersection matrix. -/
theorem modelNormalizedMultidegree_verticalClass [IsProper x]
    (hD : ∀ t, topologicalKrullDim (modelComponent x t) ≤ 1) (a : V → ℤ) :
    modelNormalizedMultidegree x e hD (modelVerticalClass x e hI a) =
      Matrix.mulVec (fun j t ↦ modelComponentIntersection x (e j) (e t) /
        modelComponentConstantDegree x (e j) : Matrix V V ℤ) a := by
  change modelNormalizedMultidegree x e hD (∑ j, a j • Additive.ofMul _) = _
  rw [map_sum]
  simp only [map_zsmul]
  ext j
  simp only [Finset.sum_apply, zsmul_eq_mul, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro t _
  change a t * ((modelComponentHom x (e j)).picDegree (Scheme.Pic.mapHom (modelComponentι x (e j))
      (dualIdealPic (modelComponentι x (e t)).ker (hI (e t)))) /
        modelComponentConstantDegree x (e j)) = _
  rw [picDegree_map_dualIdealPic_eq_intersection x (e j) (e t) (hI (e t)), mul_comm]

/-- A vertical effective Cartier divisor with coefficients in `ℕ` has the
class obtained by applying the vertical divisor homomorphism. -/
theorem modelVerticalClass_of_nat (n : V → ℕ) :
    (modelVerticalClass x e hI (fun j ↦ (n j : ℤ))).toMul =
      dualIdealPic (∏ j, (modelComponentι x (e j)).ker ^ n j)
        (Finset.prod_induction _ (fun I : X.IdealSheafData ↦ I.IsInvertible)
          (fun _ _ hI hJ ↦ hI.mul hJ)
          (Scheme.IdealSheafData.one_eq_top ▸ Scheme.IdealSheafData.isInvertible_top)
          (fun j _ ↦ (hI (e j)).pow (n j))) := by
  rw [dualIdealPic_prod Finset.univ _ (fun j ↦ (hI (e j)).pow (n j))]
  change Additive.toMul (∑ j, (n j : ℤ) • Additive.ofMul
    (dualIdealPic (modelComponentι x (e j)).ker (hI (e j)))) = _
  rw [toMul_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [natCast_zsmul, toMul_nsmul, toMul_ofMul]
  exact (dualIdealPic_pow (hI (e j)) (n j)).symm

/-- On each closed-fibre component, the degree of the class of a vertical
divisor is the sum of its weighted intersection entries. -/
theorem modelComponentDegree_verticalClass [IsProper x]
    (s : ModelComponentIndex x) (hD : topologicalKrullDim (modelComponent x s) ≤ 1) (a : V → ℤ) :
    (modelComponentHom x s).picDegree (Scheme.Pic.mapHom (modelComponentι x s)
      (modelVerticalClass x e hI a).toMul) = ∑ j, a j * modelComponentIntersection x s (e j) := by
  let d := (modelComponentPicDegreeHom x s hD).comp (Scheme.Pic.mapHom (modelComponentι x s)).toAdditive
  change d (∑ j, a j • Additive.ofMul (dualIdealPic (modelComponentι x (e j)).ker (hI (e j)))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, zsmul_eq_mul]
  exact congrArg (a j * ·) (picDegree_map_dualIdealPic_eq_intersection x s (e j) (hI (e j)))

end Vertical

/-- The principal closed-fibre divisor has degree zero on every component. -/
theorem sum_modelComponentIntersection_mul_multiplicity_eq_zero
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {C X : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i)
    {V : Type v} [Fintype V] (e : V ≃ ModelComponentIndex x) (s : ModelComponentIndex x) :
    ∑ j, modelComponentIntersection x s (e j) * ((modelComponentMultiplicity x (e j)).toNat : ℤ) = 0 := by
  let : IsProper x := hmodel.2.1
  let : Finite (ModelComponentIndex x) := finite_modelComponentIndex x
  let : Fintype (ModelComponentIndex x) := Fintype.ofFinite _
  let J := (modelClosedFibreι x).ker
  have hI := isInvertible_modelComponent_ker c x i hc hmodel
  obtain ⟨n, hn, hlen⟩ := modelClosedFibre_factorization c x i hc hmodel
  obtain ⟨hJ, ⟨eJ⟩⟩ := modelClosedFibre_principal c x i hc hmodel
  have hprod : (∏ j, (modelComponentι x (e j)).ker ^ n (e j)) = J :=
    (Fintype.prod_equiv e _ _ fun _ ↦ rfl).trans hn.symm
  let : J.toModulesᵛ.IsInvertible := hJ.isInvertible_dual_toModules
  have : SheafOfModules.IsInvertible.{u, u, u} (𝟙_ X.Modules) :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u} (R := X.ringCatSheaf)
  have : Scheme.Modules.IsInvertible (𝟙_ X.Modules) :=
    Scheme.Modules.IsInvertible.of_sheafOfModules _
  have hclass : (modelVerticalClass x e hI (fun j ↦ (n (e j) : ℤ))).toMul = 1 :=
    (modelVerticalClass_of_nat x e hI (n ∘ e)).trans
      ((dualIdealPic_congr hprod _ hJ).trans
        ((Scheme.Pic.ofIsInvertible_eq_of_iso eJ).trans Scheme.Pic.ofIsInvertible_unit))
  have h := modelComponentDegree_verticalClass x e hI s
    (topologicalKrullDim_modelComponent c x i hc hmodel s).le (fun j ↦ (n (e j) : ℤ))
  rw [hclass, map_one, componentPicDegree_one] at h
  refine Eq.trans ?_ h.symm
  apply Finset.sum_congr rfl
  intro j _
  rw [(hlen (e j)).2, ENat.toNat_natCast, mul_comm]

end Langlands.AbelianScheme
