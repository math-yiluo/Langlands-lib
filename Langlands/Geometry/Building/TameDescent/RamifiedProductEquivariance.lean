import Langlands.Geometry.Building.TameDescent.RamifiedBaseChangeForward
import Langlands.Geometry.Building.TameDescent.RamifiedBaseChangeReflection
import Langlands.Geometry.Building.TameDescent.ComparisonKernelDescent
import Langlands.Geometry.Building.KPMoyPrasadProductExistence
import Langlands.Geometry.Building.KPMoyPrasadProductEquivarianceCases

/-! # Equivariance of the product comparison through a tame base change -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Geometry.Building.MaximalUnramified

section Abstract

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

set_option maxHeartbeats 1000000 in
/-- A specified product comparison is surjective, and its kernel is the depth-`s` subgroup. -/
theorem BuildingData.IsMoyPrasadProductHom.surjective_and_eq_one_iff
    (hex : UnramifiedMoyPrasadProductExistenceStatement.{u})
    {B : BuildingData F H} {hT : IsTorus B.centralizer.Z} {x : B.Apartment} {r s : ℝ≥0}
    {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ) :
    Function.Surjective φ ∧ ∀ g : B.minimalCongruentMoyPrasad hT x r,
      φ g = 1 ↔ (g : rationalPoints H) ∈ B.minimalCongruentMoyPrasad hT x s := by
  refine Exists.elim (hex F H B hT x r s hr hrs hs hWeak) (fun φ₀ h₀ => ?_)
  have hφ₀ : φ = φ₀ := h₀.2.2.2 φ hφ
  subst hφ₀
  refine ⟨h₀.2.1, fun g => ?_⟩
  rw [← MonoidHom.mem_ker, h₀.2.2.1, Subgroup.mem_subgroupOf]

/-- A specified product comparison exists. -/
theorem BuildingData.exists_isMoyPrasadProductHom
    (hex : UnramifiedMoyPrasadProductExistenceStatement.{u})
    (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)) :
    ∃ φ : B.UnramifiedMoyPrasadHom hT x r s, B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ :=
  (hex F H B hT x r s hr hrs hs hWeak).imp fun _ h => h.1

/-- In the congruence range, an automorphism mapping `x` to `x'` commutes with the specified
product comparisons. -/
theorem BuildingData.IsMoyPrasadProductHom.commutes_of_congruenceRange
    (hcong : UnramifiedMoyPrasadProductCongruenceRangeStatement.{u})
    {B B' : BuildingData F H} {hT : IsTorus B.centralizer.Z} {hT' : IsTorus B'.centralizer.Z}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {hWeak' : IsWeaklyInducedTorus F (B'.centralizerTorus hT')}
    {θ : H ≅ H} {x : B.Apartment} {x' : B'.Apartment} (hθ : B.AutomorphismMapsPoint B' θ x x')
    {r s : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    (hrange : MoyPrasadCongruenceRange r s)
    {φ : B.UnramifiedMoyPrasadHom hT x r s} {φ' : B'.UnramifiedMoyPrasadHom hT' x' r s}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (hφ' : B'.IsMoyPrasadProductHom hT' x' hr hrs hs hWeak' φ') :
    MoyPrasadHom.Commutes (rationalPoints.map θ.hom)
      (GenericLie.map (fixedFieldIntegers F) θ.hom).toAddMonoidHom φ φ' :=
  (hcong F H B B' hT hT' hWeak hWeak' θ x x' hθ r s hr hrs hs hrange φ φ' hφ hφ').2

end Abstract

section Tame

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L : IntermediateField F (SeparableClosure F)}
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]
  [FiniteDimensional F L] [ValuativeExtension F L]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

set_option synthInstance.maxHeartbeats 200000 in
private local instance tameEquivarianceAffine :
    IsAffineHom (baseChanged (inertiaFixedField F) (inertiaFixedField L) H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom
    (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L)))
  infer_instance

local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "O" => fixedFieldIntegers F
local notation "O'" => fixedFieldIntegers L
local notation "Ω" => SeparableClosure F
local notation "T'" X => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (baseMap K K')) X
local notation "ιP" => rationalExtend (inertiaFixedField F) (inertiaFixedField L) H
local notation "ιV" => GenericLie.baseChangeMap (fixedFieldIntegers F) (fixedFieldIntegers L)
  (inertiaFixedField L) H

omit [FiniteDimensional F L] [ValuativeExtension F L] in
/-- Scalar extension of tangent vectors intertwines the differential of a group-scheme
endomorphism with the differential of its base change. -/
theorem baseChangeMap_genericLie_map (f : H ⟶ H) (X : GenericLie O H) :
    ιV (GenericLie.map O f X) =
      GenericLie.map O' ((GroupScheme.baseChange (algebraBaseMap K K')).map f) (ιV X) := by
  change Additive.ofMul
      (@Lie.kernelFieldExtension (inertiaFixedField F) (inertiaFixedField L) _ _ _ H
        (Lie.targetMap f (inertiaFixedField F) (Additive.toMul X))) =
    Additive.ofMul
      (Lie.targetMap ((GroupScheme.baseChange (algebraBaseMap K K')).map f)
        (inertiaFixedField L)
        (@Lie.kernelFieldExtension (inertiaFixedField F) (inertiaFixedField L) _ _ _ H
          (Additive.toMul X)))
  exact congrArg Additive.ofMul (Lie.kernelFieldExtension_target f (Additive.toMul X))

namespace BuildingData

set_option maxHeartbeats 4000000 in
/-- **Scalar extension square of the product comparison.** Let `K'/K` be the finite Galois
extension of maximal unramified fields induced by a finite extension `L/F` with ramification
index `e`, of degree prime to the degree of a finite Galois splitting field `E` of the
centralizer torus of `B`. Let `R` be a base change of `B` to `K'` with weakly induced
centralizer torus, `D` an induced power factorization whose induced torus stays induced over
`K'`, and `y` a point of the upper apartment at which the nonzero root filtrations of `B` at
`x` are the preimages at `e` times the depth. For `n ≤ e·r` and `m ≤ e·s`, scalar extension
carries the depth-`r` group and Lie lattice of `B` at `x` into the depth-`n` ones of `R` at
`y`, and commutes with the specified product comparisons of `B` at depths `(r, s)` and of `R`
at depths `(n, m)`. -/
theorem baseChange_productHom_commutes_of_comparison [FiniteDimensional K K'] [IsGalois K K']
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ} (he : IsRamificationIndex F L e)
    (he₀ : 0 < e) (B : BuildingData F H)
    (R : IntegerValuationBuildingData.BaseChange (valuation L) B)
    (hT : IsTorus B.centralizer.Z) (hC : IsTorus R.buildingData.centralizer.Z)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
    (hWeakC : IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R.buildingData hC))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hE : IsSplitTorus (baseChanged K E B.centralizer.Z))
    (hc : (Module.finrank K K').Coprime (Module.finrank K E))
    (D : WeaklyInducedFactorization F (B.centralizerTorus hT)) [IsAffine D.induced.X.left]
    [IsAffine (T' D.induced).X.left] (hU : IsInducedTorus (T' D.induced))
    (x : B.Apartment) (y : R.buildingData.Apartment)
    (hF : ∀ a : characterLattice B.S, a ≠ 0 → ∀ r : ℝ, B.apartment.filtration x a r =
      (R.buildingData.apartment.filtration y
        (characterLattice.baseChange (algebraBaseMap K K') B.S a) ((e : ℝ) * r)).comap ιP)
    {r s n m : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hn : 0 < n} {hnm : n ≤ m} {hm : m ≤ 2 * n}
    (hnr : n ≤ (e : ℝ≥0) * r) (hms : m ≤ (e : ℝ≥0) * s)
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    {ψ : BuildingData.UnramifiedMoyPrasadHom (F := L) R.buildingData hC y n m}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (hψ : BuildingData.IsMoyPrasadProductHom (F := L) R.buildingData hC y hn hnm hm hWeakC ψ) :
    (B.minimalCongruentMoyPrasad hT x r ≤
        (BuildingData.minimalCongruentMoyPrasad (F := L) R.buildingData hC y n).comap ιP ∧
      ∀ X ∈ B.moyPrasadDepthLie hT x r,
        ιV X ∈ BuildingData.moyPrasadDepthLie (F := L) R.buildingData hC y n) ∧
      MoyPrasadHom.Commutes ιP ιV φ ψ := by
  have hfr := B.baseChange_forward R j hj he he₀ hT hC hWeak hWeakC E hE hc D hU x y hF hr hnr
  have hfs := B.baseChange_forward R j hj he he₀ hT hC hWeak hWeakC E hE hc D hU x y hF
    (hr.trans_le hrs) hms
  have hroots := B.rationalExtend_mem_filtration_of_comparison R x y hF hnr
  have : IsAffine (T' (B.centralizerTorus hT)).X.left :=
    (inferInstance : IsAffine (BuildingData.centralizerTorus (F := L) R.buildingData hC).X.left)
  have hrefl := comap_minimalCongruentPoints_mulDepth_of_coprime F L j hj he he₀
    (B.centralizerTorus hT) hT hC hWeak hWeakC E hE hc hr
  have hPT : ∀ t ∈ minimalCongruentPoints F (B.centralizerTorus hT) hT r,
      rationalExtend K K' B.centralizer.Z t ∈
        minimalCongruentPoints L (BuildingData.centralizerTorus (F := L) R.buildingData hC) hC n :=
    fun z hz => minimalCongruentPoints_antitone L _ hC hnr
      (Subgroup.mem_comap.mp ((SetLike.ext_iff.mp hrefl z).mpr hz))
  have hdT : ∀ Z ∈ minimalCongruentLie F (B.centralizerTorus hT) hT r,
      GenericLie.baseChangeMap O O' K' B.centralizer.Z Z ∈
        minimalCongruentLie L (BuildingData.centralizerTorus (F := L) R.buildingData hC) hC n :=
    fun Z hZ => torusLieExtend_mem_minimalCongruentLie F L j hj he he₀ (B.centralizerTorus hT)
      hT hC D hU hr hnr hZ
  have hTsq := B.baseChange_torusHom_commutes R j hj he he₀ hT hC hr hrs hs hn hnm hm hms
    hWeak hWeakC D hU
  exact ⟨hfr, B.baseChange_productHom_commutes R hT x hC y hφ hψ (fun g hg => hfr.1 hg) hfr.2
    hfs.2 hroots hPT hdT hTsq⟩

set_option maxHeartbeats 4000000 in
/-- **Kernel reflection of the product comparison.** In the setting of the group reflection
`comap_minimalCongruentMoyPrasad_mulDepth_le`, with `y` fixed by `Gal(K'/K)`, suppose the
depth-`m/e` subgroup of `B` at `x` is the depth-`s` subgroup. If an element of the depth-`r`
group of `B` at `x` extends to an element killed by the specified product comparison of `R`
at `y` and depths `(n, m)`, then it is killed by the specified product comparison of `B` at
`x` and depths `(r, s)`. -/
theorem productHom_eq_one_of_baseChange (hex : UnramifiedMoyPrasadProductExistenceStatement.{u})
    [FiniteDimensional K K'] [IsGalois K K']
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ} (he : IsRamificationIndex F L e)
    (he₀ : 0 < e) (hdeg : IsUnit ((Module.finrank K K' : ℕ) : (valuation L).valuationSubring))
    (B : BuildingData F H) (R : IntegerValuationBuildingData.BaseChange (valuation L) B)
    (hT : IsTorus B.centralizer.Z) (hC : IsTorus R.buildingData.centralizer.Z)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
    (hWeakC : IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R.buildingData hC))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hE : IsSplitTorus (baseChanged K E B.centralizer.Z))
    (hc : (Module.finrank K K').Coprime (Module.finrank K E))
    (x : B.Apartment) (y : R.buildingData.Apartment)
    (hF : ∀ a : characterLattice B.S, a ≠ 0 → ∀ r : ℝ, B.apartment.filtration x a r =
      (R.buildingData.apartment.filtration y
        (characterLattice.baseChange (algebraBaseMap K K') B.S a) ((e : ℝ) * r)).comap ιP)
    (hy : ∀ σ : K' ≃ₐ[K] K', RootFunctionFamily.galoisAction K K' B.S H σ y.val = y.val)
    {r s n m : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hn : 0 < n} {hnm : n ≤ m} {hm : m ≤ 2 * n}
    (hwin : B.minimalCongruentMoyPrasad hT x (m / e) = B.minimalCongruentMoyPrasad hT x s)
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    {ψ : BuildingData.UnramifiedMoyPrasadHom (F := L) R.buildingData hC y n m}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (hψ : BuildingData.IsMoyPrasadProductHom (F := L) R.buildingData hC y hn hnm hm hWeakC ψ) :
    ∀ (h : B.minimalCongruentMoyPrasad hT x r)
      (h₁ : BuildingData.minimalCongruentMoyPrasad (F := L) R.buildingData hC y n),
      (h₁ : rationalPoints (baseChanged K K' H)) = ιP h → ψ h₁ = 1 → φ h = 1 := by
  have hkerφ := (BuildingData.IsMoyPrasadProductHom.surjective_and_eq_one_iff hex hφ).2
  have hkerψ :=
    (BuildingData.IsMoyPrasadProductHom.surjective_and_eq_one_iff (F := L) hex hψ).2
  have hm₀ : (0 : ℝ≥0) < m / e := div_pos (hn.trans_le hnm) (by exact_mod_cast he₀)
  have hgrp := B.comap_minimalCongruentMoyPrasad_mulDepth_le R j hj he he₀ hT hC hWeak hWeakC
    E hE hc x y hF hy hdeg hm₀
  have hem : (e : ℝ≥0) * (m / e) = m := mul_div_cancel₀ _ (by exact_mod_cast he₀.ne')
  intro h h₁ hh₁ hone
  have h1 := (hkerψ h₁).mp hone
  have h3 : (h : rationalPoints H) ∈ B.minimalCongruentMoyPrasad hT x (m / e) := by
    refine hgrp (Subgroup.mem_comap.mpr ?_)
    rw [hem, ← hh₁]
    exact h1
  exact (hkerφ h).mpr (hwin ▸ h3)

end BuildingData

end Tame

end Langlands.Geometry.Building.MaximalUnramified
