import Langlands.AbelianScheme.RegularModel.CartierSumEuler
import Langlands.AbelianScheme.RegularModel.ComponentEulerFormula
import Langlands.AbelianScheme.RegularModel.ModelComponentMultidegree
import Langlands.AbelianScheme.RegularModel.ModelFibreEuler
import WeilConjectures.AlgebraicGeometry.Modules.PullbackUnit

/-! # Euler characteristics of closed-fibre divisors -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped BigOperators AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

private theorem eulerChar_pullback_of_isIso {k : Type u} [Field k] {Y Z : Scheme.{u}}
    [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))] (e : Y ⟶ Z) [IsIso e]
    [e.IsOver (Spec (.of k))] (M : Z.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pullback e).obj M).eulerChar k = M.eulerChar k := by
  simp only [Scheme.Modules.eulerChar, Scheme.Modules.finrankH_pullback_of_isIso e]

private def subschemeEuler {k : Type u} [Field k] {Y X : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (i : Y ⟶ X) [IsClosedImmersion i]
    (J : X.IdealSheafData) (h : i.ker ≤ J) : ℤ :=
  let : J.subscheme.Over (Spec (.of k)) := ⟨subschemeToClosedImmersion i h ≫ p⟩
  (𝟙_ J.subscheme.Modules).eulerChar k

private theorem subschemeEuler_congr {k : Type u} [Field k] {Y X : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (i : Y ⟶ X) [IsClosedImmersion i]
    {J L : X.IdealSheafData} (h : J = L) (hJ : i.ker ≤ J) (hL : i.ker ≤ L) :
    subschemeEuler p i J hJ = subschemeEuler p i L hL := by
  subst L
  rfl

private theorem subschemeEuler_eq_of_isClosedImmersion {k : Type u} [Field k] {Y X Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) (i : Y ⟶ X) [IsClosedImmersion i]
    (f : Z ⟶ Y) [IsClosedImmersion f] {J : X.IdealSheafData} (hJ : i.ker ≤ J)
    (h : (f ≫ i).ker = J) :
    let : Z.Over (Spec (.of k)) := ⟨f ≫ p⟩
    subschemeEuler p i J hJ = (𝟙_ Z.Modules).eulerChar k := by
  subst J
  let j := f ≫ i
  let e := j.toImage
  let a := subschemeToClosedImmersion i hJ
  have he : e ≫ a = f := by
    apply (cancel_mono i).mp
    rw [Category.assoc, subschemeToClosedImmersion_comp, Scheme.Hom.toImage_imageι]
  let : Z.Over (Spec (.of k)) := ⟨f ≫ p⟩
  let : j.ker.subscheme.Over (Spec (.of k)) := ⟨a ≫ p⟩
  have he' : e.IsOver (Spec (.of k)) := ⟨by change e ≫ a ≫ p = f ≫ p; rw [← Category.assoc, he]⟩
  let : IsIso e := inferInstanceAs (IsIso j.toImage)
  let N := SheafOfModules.unit j.ker.subscheme.ringCatSheaf
  have : N.IsQuasicoherent := SheafOfModules.isQuasicoherent_unit
  change Scheme.Modules.eulerChar k N = _
  exact (eulerChar_pullback_of_isIso e N).symm.trans
    (Scheme.Modules.eulerChar_congr k (Scheme.Modules.pullbackObjUnitIso e))

section Model

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) (D : RegularModelNumericalData x)

local notation "k" => IsLocalRing.ResidueField R
local notation "Y" => modelClosedFibre x
local notation "p" => modelClosedFibreHom x
local notation "ι" => modelClosedFibreι x
local notation "V" => Fin D.type.n
local notation "C" => fun j : V ↦ modelComponent x (D.components j)
local notation "jι" => fun j : V ↦ modelComponentι x (D.components j)
local notation "jp" => fun j : V ↦ modelComponentHom x (D.components j)
local notation "I" => fun j : V ↦ Scheme.Hom.ker (jι j)

private abbrev componentSumIdeal (n : V → ℕ) : X.IdealSheafData := ∏ j, (I j) ^ n j

private theorem componentSumIdeal_isInvertible (n : V → ℕ) :
    (componentSumIdeal x D n).IsInvertible :=
  Finset.prod_induction _ (fun J : X.IdealSheafData ↦ J.IsInvertible)
    (fun _ _ h₁ h₂ ↦ h₁.mul h₂)
    (Scheme.IdealSheafData.one_eq_top ▸ Scheme.IdealSheafData.isInvertible_top)
    (fun j _ ↦ (D.ideal_invertible j).pow (n j))

private theorem componentSumIdeal_add_single (n : V → ℕ) (j : V) :
    componentSumIdeal x D (n + Pi.single j 1) = componentSumIdeal x D n * I j := by
  simp only [componentSumIdeal, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl, pow_zero]
  · simp

private theorem componentSum_eulerChar_restrict [IsProper x]
    (hD : ∀ j, topologicalKrullDim (C j) ≤ 1) (n : V → ℕ) (j : V) :
    let : (C j).Over (Spec (.of k)) := ⟨jp j⟩
    ((Scheme.Modules.pullback (jι j)).obj (componentSumIdeal x D n).toModules).eulerChar k =
      (modelComponentConstantDegree x (D.components j) : ℤ) -
        (modelComponentH1Dimension x (D.components j) : ℤ) -
        ∑ t, (n t : ℤ) * D.type.intersection t j := by
  let E := C j
  let q := jp j
  let f := jι j
  let J := componentSumIdeal x D n
  let : E.Over (Spec (.of k)) := ⟨q⟩
  let : IsProper q := inferInstanceAs (IsProper (jp j))
  let : IsIntegral E := isIntegral_modelComponent x (D.components j)
  let hJ : J.IsInvertible := componentSumIdeal_isInvertible x D n
  let : J.toModules.IsInvertible := hJ.isInvertible_toModules
  let : J.toModulesᵛ.IsInvertible := hJ.isInvertible_dual_toModules
  let L : E.Modules := (Scheme.Modules.pullback f).obj J.toModules
  let M : E.Modules := (Scheme.Modules.pullback f).obj J.toModulesᵛ
  have hdi : IsIso (Scheme.Modules.dualEvaluation J.toModules) :=
    Scheme.Modules.isIso_dualEvaluation J.toModules
  let e : L ⊗ M ≅ 𝟙_ E.Modules :=
    Functor.Monoidal.μIso (Scheme.Modules.pullback f) _ _ ≪≫
      (Scheme.Modules.pullback f).mapIso
        (@asIso _ _ _ _ (Scheme.Modules.dualEvaluation J.toModules) hdi) ≪≫
      Scheme.Modules.pullbackObjUnitIso f
  have hdual0 := integralCurve_degree_tensorObj q (hD j) L M
  dsimp only at hdual0
  have hzero : (𝟙_ E.Modules).degree k = 0 := sub_self _
  have hdual : (0 : ℤ) = L.degree k + M.degree k :=
    hzero.symm.trans ((Scheme.Modules.degree_congr k e).symm.trans hdual0)
  have hI (t : ModelComponentIndex x) : (modelComponentι x t).ker.IsInvertible := by
    have h := D.ideal_invertible (D.components.symm t)
    rwa [Equiv.apply_symm_apply] at h
  have hdeg := modelComponentDegree_verticalClass x D.components hI (D.components j)
    (hD j) (fun t ↦ (n t : ℤ))
  rw [modelVerticalClass_of_nat] at hdeg
  have hd : M.degree k = ∑ t, (n t : ℤ) * D.type.intersection t j := by
    have hp : q.picDegree (Scheme.Pic.mapHom f (dualIdealPic J hJ)) = M.degree k := by
      rw [Scheme.Hom.picDegree_eq]
      change ((fromSkeleton E.Modules).obj (Scheme.Pic.map f (Scheme.Pic.ofIsInvertible J.toModulesᵛ)).val).degree k = _
      exact Scheme.Modules.degree_congr k (fromSkeletonToSkeletonIso _ ≪≫
        (Scheme.Modules.pullback f).mapIso (Scheme.Pic.ofIsInvertibleIso J.toModulesᵛ))
    calc
      M.degree k = q.picDegree (Scheme.Pic.mapHom f (dualIdealPic J hJ)) := hp.symm
      _ = ∑ t, (n t : ℤ) * modelComponentIntersection x (D.components j) (D.components t) := hdeg
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        exact congrArg ((n t : ℤ) * ·)
          ((D.intersection_eq j t).symm.trans (D.type.symmetric.apply t j))
  have hχ := eulerChar_unit_eq_finrankΓ_sub_arithmeticGenus_of_dim_le_one q (hD j)
  change (𝟙_ E.Modules).eulerChar k = (modelComponentConstantDegree x (D.components j) : ℤ) -
    (modelComponentH1Dimension x (D.components j) : ℤ) at hχ
  change L.eulerChar k = _
  rw [hd] at hdual
  simp only [Scheme.Modules.degree] at hdual
  have hu : Scheme.Modules.eulerChar k (SheafOfModules.unit E.ringCatSheaf) =
      (𝟙_ E.Modules).eulerChar k := rfl
  linarith only [hdual, hχ, hu]

private theorem componentSumEuler_step [IsProper x] [IsClosedImmersion ι]
    (hD : ∀ j, topologicalKrullDim (C j) ≤ 1) (n : V → ℕ) (j : V)
    (hn : (ι).ker ≤ componentSumIdeal x D n)
    (hn' : (ι).ker ≤ componentSumIdeal x D (n + Pi.single j 1)) :
    subschemeEuler p ι (componentSumIdeal x D (n + Pi.single j 1)) hn' =
      subschemeEuler p ι (componentSumIdeal x D n) hn +
        ((modelComponentConstantDegree x (D.components j) : ℤ) -
          (modelComponentH1Dimension x (D.components j) : ℤ)) -
        ∑ t, (n t : ℤ) * D.type.intersection t j := by
  let J := componentSumIdeal x D n
  let K := I j
  let g := (modelComponentIdeal x (D.components j)).subschemeι
  have hK : (ι).ker ≤ K := by
    change (ι).ker ≤ (g ≫ ι).ker
    rw [Scheme.Hom.ker_comp, ← Scheme.IdealSheafData.map_bot ι]
    exact Scheme.IdealSheafData.map_mono _ bot_le
  have hmul := componentSumIdeal_add_single x D n j
  have hJK : (ι).ker ≤ J * K := hmul ▸ hn'
  let a := subschemeToClosedImmersion ι hn
  let b := subschemeToClosedImmersion ι hK
  let c := subschemeToClosedImmersion ι hJK
  let : IsClosedImmersion (jι j) := inferInstanceAs (IsClosedImmersion (g ≫ ι))
  let e := (jι j).toImage
  let : IsIso e := inferInstanceAs (IsIso (jι j).toImage)
  have he : e ≫ b = g := by
    apply (cancel_mono ι).mp
    rw [Category.assoc, subschemeToClosedImmersion_comp, Scheme.Hom.toImage_imageι]
  let : K.subscheme.Over (Spec (.of k)) := ⟨b ≫ p⟩
  let : (C j).Over (Spec (.of k)) := ⟨jp j⟩
  have : e.IsOver (Spec (.of k)) := ⟨by change e ≫ b ≫ p = g ≫ p; rw [← Category.assoc, he]⟩
  let : J.toModules.IsInvertible := (componentSumIdeal_isInvertible x D n).isInvertible_toModules
  let L : K.subscheme.Modules := (Scheme.Modules.pullback K.subschemeι).obj J.toModules
  have : L.IsQuasicoherent := Scheme.Modules.IsInvertible.isQuasicoherent L
  have hL : L.eulerChar k = ((Scheme.Modules.pullback (jι j)).obj J.toModules).eulerChar k :=
    (eulerChar_pullback_of_isIso e L).symm.trans (Scheme.Modules.eulerChar_congr k
      (pullbackCompOfEq e K.subschemeι (jι j) (Scheme.Hom.toImage_imageι _) J.toModules))
  have hχ := cartierSum_eulerChar p ι J K (componentSumIdeal_isInvertible x D n)
    (D.ideal_invertible j) a (subschemeToClosedImmersion_comp ι hn)
    b (subschemeToClosedImmersion_comp ι hK) c (subschemeToClosedImmersion_comp ι hJK)
  change subschemeEuler p ι (J * K) hJK = subschemeEuler p ι J hn + L.eulerChar k at hχ
  rw [subschemeEuler_congr p ι hmul hn' hJK, hχ, hL, componentSum_eulerChar_restrict x D hD n j]
  ring

private theorem componentSumEuler_formula [IsProper x] [IsClosedImmersion ι]
    (hD : ∀ j, topologicalKrullDim (C j) ≤ 1) (m : V → ℕ)
    (hm : (ι).ker = componentSumIdeal x D m) (n : V → ℕ) (hn : n ≤ m) :
    2 * subschemeEuler p ι (componentSumIdeal x D n)
      (hm ▸ prod_pow_idealSheaf_le_of_ge I hn) =
      (∑ j, (n j : ℤ) * (2 * D.type.constantDegree j * (1 - (D.type.componentGenus j : ℤ)) +
        D.type.intersection j j)) -
      ∑ j, ∑ t, (n j : ℤ) * (n t : ℤ) * D.type.intersection j t := by
  classical
  let b (j : V) := (modelComponentConstantDegree x (D.components j) : ℤ) -
    (modelComponentH1Dimension x (D.components j) : ℤ)
  let χ (a : V → ℕ) := if ha : a ≤ m then
    subschemeEuler p ι (componentSumIdeal x D a) (hm ▸ prod_pow_idealSheaf_le_of_ge I ha)
    else 0
  have h0 : χ 0 = 0 := by
    have hle : (0 : V → ℕ) ≤ m := fun j ↦ Nat.zero_le (m j)
    change (if ha : (0 : V → ℕ) ≤ m then _ else _) = _
    rw [dite_eq_left_of_eq_true (eq_true hle)]
    have hJ : componentSumIdeal x D 0 = ⊤ := by
      simp only [componentSumIdeal, Pi.zero_apply, pow_zero, Finset.prod_const_one]
      exact Scheme.IdealSheafData.one_eq_top
    rw [subschemeEuler_congr p ι hJ _ le_top]
    let J : X.IdealSheafData := ⊤
    let : J.subscheme.Over (Spec (.of k)) := ⟨subschemeToClosedImmersion ι le_top ≫ p⟩
    exact Scheme.Modules.eulerChar_eq_zero_of_isZero k (Scheme.Modules.isZero_of_isEmpty _)
  have hstep (a : V → ℕ) (j : V) (ha : a + Pi.single j 1 ≤ m) :
      χ (a + Pi.single j 1) = χ a + b j - ∑ t, (a t : ℤ) * D.type.intersection t j := by
    have hale : a ≤ m := le_trans (show a ≤ a + Pi.single j 1 from fun t ↦ Nat.le_add_right _ _) ha
    simp only [χ, dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hale)]
    exact componentSumEuler_step x D hD a j _ _
  have hb (j : V) : b j = D.type.constantDegree j * (1 - (D.type.componentGenus j : ℤ)) := by
    have hg := congrArg (fun z : ℕ ↦ (z : ℤ)) (D.componentGenus_eq j)
    push_cast at hg
    rw [Int.toNat_of_nonneg (D.type.constantDegree_pos j).le] at hg
    dsimp only [b]
    rw [← D.constantDegree_eq, ← hg]
    ring
  have hformula := componentEulerFormula D.type.intersection D.type.symmetric b χ m h0 hstep n hn
  simpa only [χ, dite_eq_left_of_eq_true (eq_true hn), hb, mul_assoc] using hformula

end Model

section RegularModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {C X : Scheme.{u}}
    (c : C ⟶ Spec (.of K)) (x : X ⟶ Spec (.of R)) (i : C ⟶ X)
    (hc : IsSmoothProperCurve c) (hmodel : IsRegularProperModel c x i)
    (D : RegularModelNumericalData x)

local notation "k" => IsLocalRing.ResidueField R
local notation "Y" => modelClosedFibre x
local notation "p" => modelClosedFibreHom x
local notation "ι" => modelClosedFibreι x
local notation "V" => Fin D.type.n
local notation "m₀" => fun j : V ↦ Int.toNat (D.type.multiplicity j)

include hc hmodel in
private theorem componentSumIdeal_multiplicity_eq :
    (ι).ker = componentSumIdeal x D m₀ := by
  let : IsProper x := hmodel.2.1
  let : Finite (ModelComponentIndex x) := finite_modelComponentIndex x
  let : Fintype (ModelComponentIndex x) := Fintype.ofFinite _
  obtain ⟨a, ha, hmem⟩ := modelClosedFibre_factorization c x i hc hmodel
  rw [ha]
  symm
  refine Fintype.prod_equiv D.components _ _ fun j ↦ ?_
  have hm : a (D.components j) = (D.type.multiplicity j).toNat :=
    ENat.natCast_inj.mp ((hmem (D.components j)).2.symm.trans (D.multiplicity_eq j))
  rw [hm]

include hc hmodel in
private theorem componentSumIdeal_reduction_eq :
    ((Y).nilradical.subschemeι ≫ ι).ker = componentSumIdeal x D (fun _ ↦ 1) := by
  let : IsProper x := hmodel.2.1
  let : Finite (ModelComponentIndex x) := finite_modelComponentIndex x
  let : Fintype (ModelComponentIndex x) := Fintype.ofFinite _
  rw [modelClosedFibre_reduction_ker c x i hc hmodel]
  simp only [componentSumIdeal, pow_one]
  exact (Fintype.prod_equiv D.components _ _ fun _ ↦ rfl).symm

include hc hmodel in
/-- The genus of the numerical type is the genus of the generic curve. -/
theorem numericalData_hasGenus : D.type.HasGenus (c.genus : ℤ) := by
  let : IsProper x := hmodel.2.1
  let : IsClosedImmersion ι := isClosedImmersion_modelClosedFibreι x
  let : (Y).Over (Spec (.of k)) := ⟨p⟩
  have hm := componentSumIdeal_multiplicity_eq c x i hc hmodel D
  have hD (j : V) := (topologicalKrullDim_modelComponent c x i hc hmodel (D.components j)).le
  have h := componentSumEuler_formula x D hD m₀ hm m₀ le_rfl
  rw [subschemeEuler_eq_of_isClosedImmersion p ι (𝟙 Y) _
    (by simpa only [Category.id_comp] using hm)] at h
  have hχ := modelClosedFibre_eulerChar_unit c x i hc hmodel
  change (𝟙_ (Y).Modules).eulerChar k = 1 - (c.genus : ℤ) at hχ
  change 2 * (𝟙_ (Y).Modules).eulerChar k = _ at h
  rw [hχ] at h
  simp only [Int.toNat_of_nonneg (D.type.multiplicity_pos _).le] at h
  have hkernel (j : V) : ∑ t, D.type.multiplicity t * D.type.intersection j t = 0 := by
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_comm] using congrFun D.type.mulVec_multiplicity j
  have hquadratic :
      (∑ j, ∑ t, D.type.multiplicity j * D.type.multiplicity t * D.type.intersection j t) = 0 := by
    simp only [mul_assoc, ← Finset.mul_sum, hkernel, mul_zero, Finset.sum_const_zero]
  rw [hquadratic, sub_zero] at h
  have hneg :
      (∑ j, D.type.multiplicity j * (2 * D.type.constantDegree j * (1 - (D.type.componentGenus j : ℤ)) +
        D.type.intersection j j)) =
      -(∑ j, D.type.multiplicity j *
        (2 * D.type.constantDegree j * ((D.type.componentGenus j : ℤ) - 1) - D.type.intersection j j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hneg] at h
  unfold NumericalType.HasGenus
  linarith only [h]

include hc hmodel in
/-- The Euler characteristic of the reduced special fibre is the sum of the
component Euler characteristics with the off-diagonal intersection correction. -/
theorem numericalData_reducedClosedFibreEuler :
    let Z := (Y).nilradical.subscheme
    let : Z.Over (Spec (.of k)) := ⟨(Y).nilradical.subschemeι ≫ p⟩
    2 * (𝟙_ Z.Modules).eulerChar k =
      (∑ j, (2 * D.type.constantDegree j * (1 - (D.type.componentGenus j : ℤ)) +
        D.type.intersection j j)) - ∑ j, ∑ t, D.type.intersection j t := by
  let : IsProper x := hmodel.2.1
  let : IsClosedImmersion ι := isClosedImmersion_modelClosedFibreι x
  have hm := componentSumIdeal_multiplicity_eq c x i hc hmodel D
  have hred := componentSumIdeal_reduction_eq c x i hc hmodel D
  have hD (j : V) := (topologicalKrullDim_modelComponent c x i hc hmodel (D.components j)).le
  have hn : (fun _ ↦ 1 : V → ℕ) ≤ m₀ := fun j ↦ by
    have := D.type.multiplicity_pos j
    show 1 ≤ Int.toNat (D.type.multiplicity j)
    omega
  have h := componentSumEuler_formula x D hD m₀ hm (fun _ ↦ 1) hn
  rw [subschemeEuler_eq_of_isClosedImmersion p ι (Y).nilradical.subschemeι _ hred] at h
  simpa only [Nat.cast_one, one_mul] using h

include hc hmodel in
/-- If every multiplicity is one then the closed fibre is reduced. -/
theorem numericalData_isReduced_of_multiplicity_eq_one (h : ∀ j, D.type.multiplicity j = 1) :
    IsReduced Y := by
  let : IsClosedImmersion ι := isClosedImmersion_modelClosedFibreι x
  have hf := componentSumIdeal_multiplicity_eq c x i hc hmodel D
  have hr := componentSumIdeal_reduction_eq c x i hc hmodel D
  have hk : (Y).nilradical.map ι = (⊥ : (Y).IdealSheafData).map ι := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (Y).nilradical, ← Scheme.Hom.ker_comp,
      Scheme.IdealSheafData.map_bot, hr, hf]
    simp only [h, Int.toNat_one]
  have hz : (Y).nilradical = ⊥ := by
    have hc := congrArg (fun J : X.IdealSheafData ↦ J.comap ι) hk
    rwa [Scheme.IdealSheafData.comap_map_of_isClosedImmersion,
      Scheme.IdealSheafData.comap_map_of_isClosedImmersion] at hc
  let r := (Y).nilradical.subschemeι
  let : IsIso r := (Scheme.isIso_subschemeι_iff_eq_bot _).mpr hz
  exact isReduced_of_isOpenImmersion (inv r)

end RegularModel

end Langlands.AbelianScheme
