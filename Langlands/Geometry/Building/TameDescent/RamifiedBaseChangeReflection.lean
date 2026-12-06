import Langlands.Geometry.Building.TameDescent.RamifiedTorusReflection
import Langlands.Geometry.Building.TameDescent.RamifiedProductBaseChangeSquares
import Langlands.Geometry.Building.TameDescent.RamifiedGroupReflection
import Langlands.Geometry.Building.TameDescent.RamifiedBlockDescent
import Langlands.Geometry.Building.MaximalUnramifiedBuildingExistence
import Langlands.Geometry.Building.UnramifiedQuasiSplitReduction
import Langlands.Geometry.Building.RootFunctionGaloisAction
import Langlands.GroupScheme.SimplyConnected.TrivialStarInnerTwist
import Langlands.BruhatTits.IntegralModels.MinimalCongruentCell

/-! # Group reflection for the base change of building data along `F^ur → L^ur` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped NNReal CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L : IntermediateField F (SeparableClosure F)}
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]
  [FiniteDimensional F L] [ValuativeExtension F L]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangeReflectionAffine :
    IsAffineHom (baseChanged (inertiaFixedField F) (inertiaFixedField L) H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom
    (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L)))
  infer_instance

local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "Ω" => SeparableClosure F

namespace BuildingData

variable (B : BuildingData F H) (R : IntegerValuationBuildingData.BaseChange (valuation L) B)

set_option maxHeartbeats 2000000 in
/-- **Torus factor reflection.** Let `K'/K` be finite Galois of degree prime to the degree of
a finite Galois splitting field `E` of the centralizer torus `Z` of `B`, with `Z` and its base
change weakly induced, and let `e` be the ramification index of `L/F`. If the scalar extension
of `g ∈ H(K)` lies in the image of the depth-`e·t` minimal congruent subgroup of the centralizer
torus of the base change, then `g` lies in the image of the depth-`t` minimal congruent
subgroup of `Z`. -/
theorem mem_torusImage_of_rationalExtend_mem [FiniteDimensional K K'] [IsGalois K K']
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ} (he : IsRamificationIndex F L e)
    (he₀ : 0 < e) (hT : IsTorus B.centralizer.Z) (hC : IsTorus R.buildingData.centralizer.Z)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
    (hWeak' : IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R.buildingData hC))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hE : IsSplitTorus (baseChanged K E B.centralizer.Z))
    (hc : (Module.finrank K K').Coprime (Module.finrank K E)) {t : ℝ≥0} (ht : 0 < t)
    {g : rationalPoints H}
    (hg : rationalExtend K K' H g ∈ BuildingData.torusImageWith (F := L) R.buildingData
      (BuildingData.minimalCongruentTorusFiltration (F := L) R.buildingData hC) ((e : ℝ≥0) * t)) :
    g ∈ B.torusImageWith (B.minimalCongruentTorusFiltration hT) t := by
  obtain ⟨z, hz, hzg⟩ := hg
  have hfix (σ : K' ≃ₐ[K] K') : rationalConjugate K K' B.centralizer.Z σ z = z := by
    apply BuildingData.centralizer_map_injective (F := L) R.buildingData
    have h1 : rationalConjugate K K' H σ (rationalPoints.map R.buildingData.centralizer.j z) =
        rationalPoints.map R.buildingData.centralizer.j
          (rationalConjugate K K' B.centralizer.Z σ z) :=
      rationalConjugate_map K K' B.centralizer.j σ z
    rw [← h1, hzg, rationalConjugate_rationalExtend]
  obtain ⟨z₀, rfl⟩ := exists_rationalExtend_eq_of_fixed K K' hfix
  have : IsAffine ((CommGroupScheme.baseChange (algebraBaseMap K K')).obj
      (B.centralizerTorus hT)).X.left :=
    (inferInstance : IsAffine (BuildingData.centralizerTorus (F := L) R.buildingData hC).X.left)
  have hrefl := comap_minimalCongruentPoints_mulDepth_of_coprime F L j hj he he₀
    (B.centralizerTorus hT) hT hC hWeak hWeak' E hE hc ht
  refine ⟨z₀, ?_, ?_⟩
  · change z₀ ∈ minimalCongruentPoints F (B.centralizerTorus hT) hT t
    rw [← hrefl]
    exact hz
  · have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
    apply rationalExtend_injective_of_isAffine K K' H
    rw [← hzg]
    exact B.rationalExtend_centralizer_j R z₀

omit [FiniteDimensional F L] [ValuativeExtension F L] in
set_option maxHeartbeats 10000000 in
/-- **Root factor reflection.** Let `K'/K` be finite Galois of degree a unit in the valuation
ring of `K'`, let `y` be a point of the apartment of the base change fixed by coefficient
conjugation, and assume that every nonzero root filtration of `B` at `x` is the preimage of
the root filtration of the pulled back character at `y`, at `e` times the depth. If the scalar
extension of `g ∈ H(K)` lies in the depth-`e·t` root block of a root of the base change, then
`g` lies in the depth-`t` minimal congruent subgroup of `B` at `x`. -/
theorem mem_of_rationalExtend_mem_filtrationBlock [FiniteDimensional K K'] [IsGalois K K']
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) (y : R.buildingData.Apartment) (e : ℕ)
    (hF : ∀ a : characterLattice B.S, a ≠ 0 → ∀ r : ℝ, B.apartment.filtration x a r =
      (R.buildingData.apartment.filtration y
        (characterLattice.baseChange (algebraBaseMap K K') B.S a) ((e : ℝ) * r)).comap
          (rationalExtend K K' H))
    (hy : ∀ σ : K' ≃ₐ[K] K', RootFunctionFamily.galoisAction K K' B.S H σ y.val = y.val)
    (hn : IsUnit ((Module.finrank K K' : ℕ) : (valuation L).valuationSubring))
    (t : ℝ≥0) (a : relativeRoots R.buildingData.i) {g : rationalPoints H}
    (hg : rationalExtend K K' H g ∈
      R.buildingData.apartment.filtrationBlock y (fun _ => (((e : ℝ≥0) * t : ℝ≥0) : ℝ)) a) :
    g ∈ B.minimalCongruentMoyPrasad hT x t := by
  classical
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have hS := B.isMaximalSplitTorus.1.1
  have hstab (σ : K' ≃ₐ[K] K')
      (c : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap K K')).obj B.S)) (r : ℝ)
      (z : rationalPoints (baseChanged K K' H))
      (hz : z ∈ R.buildingData.apartment.filtration y c r) :
      rationalConjugate K K' H σ z ∈ R.buildingData.apartment.filtration y c r := by
    have hc : characterLattice.galoisRepresentation K K' B.S σ c = c :=
      TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus B.S hS σ c
    have key : ∀ (φ : RootFunctionFamily
          ((CommGroupScheme.baseChange (algebraBaseMap K K')).obj B.S) (baseChanged K K' H))
        (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap K K')).obj B.S)),
        φ = y.val → χ = c →
        rationalConjugate K K' H σ z ∈
          rootFiltration (S := (CommGroupScheme.baseChange (algebraBaseMap K K')).obj B.S)
            ((GroupScheme.baseChange (algebraBaseMap K K')).map B.i) φ χ r →
        rationalConjugate K K' H σ z ∈ R.buildingData.apartment.filtration y c r := by
      rintro φ χ rfl rfl h
      exact h
    exact key _ _ (hy σ) hc
      ((rationalConjugate_mem_rootFiltration_iff K K' B.i σ y.val c r z).mpr hz)
  have hdstab (σ : K' ≃ₐ[K] K') (c : characterLattice R.buildingData.S) (r : ℝ)
      (z : rationalPoints (baseChanged K K' H))
      (hz : z ∈ R.buildingData.apartment.doubleFiltration y c r) :
      rationalConjugate K K' H σ z ∈ R.buildingData.apartment.doubleFiltration y c r := by
    by_cases h2 : 2 • c ∈ relativeRoots R.buildingData.i
    · rw [R.buildingData.apartment.doubleFiltration_of_mem y c r h2] at hz ⊢
      exact hstab σ _ r z hz
    · rw [R.buildingData.apartment.doubleFiltration_of_not_mem y c r h2,
        Subgroup.mem_bot] at hz ⊢
      rw [hz, map_one]
  obtain ⟨a', ha'⟩ := a
  obtain ⟨a₀, rfl⟩ :=
    (characterLattice.baseChangeEquiv (algebraBaseMap K K') B.S hS).surjective a'
  obtain ⟨u₀, v₀, hu, hv, rfl⟩ :=
    IntegerValuationBuildingData.exists_rationalExtend_filtrationBlock_factors R.buildingData
      (valuation_surjective L) (valuationSubring_isHenselian L)
      (isQuasiSplit L R.buildingData.isConnectedReductive) y ⟨_, ha'⟩ (NNReal.coe_nonneg _) hn
      (fun σ z hz => hstab σ _ _ z hz) (fun σ z hz => hdstab σ _ _ z hz) hg
  have hdepth : (((e : ℝ≥0) * t : ℝ≥0) : ℝ) = (e : ℝ) * (t : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
  have hfilt (χ χ' : characterLattice R.buildingData.S) (hχ : χ = χ') (r r' : ℝ) (hr : r = r')
      (z : rationalPoints (baseChanged K K' H))
      (hz : z ∈ R.buildingData.apartment.filtration y χ r) :
      z ∈ R.buildingData.apartment.filtration y χ' r' := by
    subst hχ
    subst hr
    exact hz
  have hne (c : characterLattice B.S)
      (hc : characterLattice.baseChange (algebraBaseMap K K') B.S c ∈
        relativeRoots R.buildingData.i) : c ≠ 0 := by
    rintro rfl
    exact hc.1 (map_zero _)
  have ha : characterLattice.baseChange (algebraBaseMap K K') B.S a₀ ∈
      relativeRoots R.buildingData.i := ha'
  have ha₀r : a₀ ∈ relativeRoots B.i := (mem_roots_baseChange_iff H B.S hS B.i a₀).mp ha
  have hu' : u₀ ∈ B.apartment.filtration x a₀ t :=
    (SetLike.ext_iff.mp (hF a₀ (hne a₀ ha) t) u₀).mpr
      (Subgroup.mem_comap.mpr (hfilt _ _ rfl _ _ hdepth _ hu))
  have e2 : characterLattice.baseChange (algebraBaseMap K K') B.S (2 • a₀) =
      2 • characterLattice.baseChange (algebraBaseMap K K') B.S a₀ := map_nsmul _ 2 a₀
  have hv' : v₀ ∈ B.apartment.doubleFiltration x a₀ t := by
    by_cases h2 : 2 • a₀ ∈ relativeRoots B.i
    · have h2' : characterLattice.baseChange (algebraBaseMap K K') B.S (2 • a₀) ∈
          relativeRoots R.buildingData.i := (mem_roots_baseChange_iff H B.S hS B.i _).mpr h2
      have h2'' : 2 • characterLattice.baseChange (algebraBaseMap K K') B.S a₀ ∈
          relativeRoots R.buildingData.i :=
        (congrArg (· ∈ relativeRoots R.buildingData.i) e2).mp h2'
      have hv2 := (SetLike.ext_iff.mp
        (R.buildingData.apartment.doubleFiltration_of_mem y _ _ h2'') _).mp hv
      exact (SetLike.ext_iff.mp (B.apartment.doubleFiltration_of_mem x a₀ _ h2) v₀).mpr
        ((SetLike.ext_iff.mp (hF _ (hne _ h2') t) v₀).mpr
          (Subgroup.mem_comap.mpr (hfilt _ _ e2.symm _ _ hdepth _ hv2)))
    · have h2' : 2 • characterLattice.baseChange (algebraBaseMap K K') B.S a₀ ∉
          relativeRoots R.buildingData.i := fun h =>
        h2 ((mem_roots_baseChange_iff H B.S hS B.i _).mp
          ((congrArg (· ∈ relativeRoots R.buildingData.i) e2).mpr h))
      have hv1 : rationalExtend K K' H v₀ = 1 := Subgroup.mem_bot.mp
        ((SetLike.ext_iff.mp
          (R.buildingData.apartment.doubleFiltration_of_not_mem y _ _ h2') _).mp hv)
      have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
      have hv0 : v₀ = 1 :=
        rationalExtend_injective_of_isAffine K K' H (hv1.trans (map_one _).symm)
      subst hv0
      exact one_mem _
  have hblock : u₀ * v₀ ∈ B.apartment.filtrationBlock x (fun _ => (t : ℝ)) a₀ := by
    rw [KPApartmentData.mem_filtrationBlock]
    exact ⟨u₀, hu', v₀, hv', rfl⟩
  exact Langlands.BruhatTits.IntegralModels.minimalCongruentFactorSet_subset B hT x t
    (some ⟨a₀, ha₀r⟩) hblock

set_option maxHeartbeats 4000000 in
/-- **Group reflection at the base change.** In the setting of the torus and root factor
reflections, the preimage under scalar extension of the depth-`e·t` minimal congruent subgroup
of the base change at `y` lies in the depth-`t` minimal congruent subgroup of `B` at `x`. -/
theorem comap_minimalCongruentMoyPrasad_mulDepth_le [FiniteDimensional K K'] [IsGalois K K']
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ} (he : IsRamificationIndex F L e)
    (he₀ : 0 < e) (hT : IsTorus B.centralizer.Z) (hC : IsTorus R.buildingData.centralizer.Z)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
    (hWeak' : IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R.buildingData hC))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hE : IsSplitTorus (baseChanged K E B.centralizer.Z))
    (hc : (Module.finrank K K').Coprime (Module.finrank K E))
    (x : B.Apartment) (y : R.buildingData.Apartment)
    (hF : ∀ a : characterLattice B.S, a ≠ 0 → ∀ r : ℝ, B.apartment.filtration x a r =
      (R.buildingData.apartment.filtration y
        (characterLattice.baseChange (algebraBaseMap K K') B.S a) ((e : ℝ) * r)).comap
          (rationalExtend K K' H))
    (hy : ∀ σ : K' ≃ₐ[K] K', RootFunctionFamily.galoisAction K K' B.S H σ y.val = y.val)
    (hn : IsUnit ((Module.finrank K K' : ℕ) : (valuation L).valuationSubring))
    {t : ℝ≥0} (ht : 0 < t) :
    (BuildingData.minimalCongruentMoyPrasad (F := L) R.buildingData hC y ((e : ℝ≥0) * t)).comap
        (rationalExtend K K' H) ≤ B.minimalCongruentMoyPrasad hT x t := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have : LocallyOfFiniteType H.X.hom := inferInstance
  have hr : 0 < (e : ℝ≥0) * t := mul_pos (by exact_mod_cast he₀) ht
  have hS := B.isMaximalSplitTorus.1.1
  refine comap_minimalCongruentMoyPrasad_le_of_factor_reflection R.buildingData hC y hr _
    (fun σ a z hz => ?_) (fun σ z hz => ?_) (fun o g hg => ?_)
  · have hc : characterLattice.galoisRepresentation K K' B.S σ a.1 = a.1 :=
      TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus B.S hS σ a.1
    have h := (RelativeRoot.rationalConjugate_mem_subgroup_iff K K' B.i σ a.1 z).mpr hz
    rw [hc] at h
    exact h
  · obtain ⟨w, rfl⟩ := hz
    exact ⟨rationalConjugate K K' B.centralizer.Z σ w,
      (rationalConjugate_map K K' B.centralizer.j σ w).symm⟩
  · cases o with
    | none =>
      exact Langlands.BruhatTits.IntegralModels.minimalCongruentFactorSet_subset B hT x t none
        (B.mem_torusImage_of_rationalExtend_mem R j hj he he₀ hT hC hWeak hWeak' E hE hc ht hg)
    | some a => exact B.mem_of_rationalExtend_mem_filtrationBlock R hT x y e hF hy hn t a hg

end BuildingData

set_option maxHeartbeats 4000000 in
/-- Reflection of minimal congruent Moy–Prasad subgroups along the maximal unramified fields
`K → K'` of a finite extension `L/F` of non-archimedean local fields with ramification index
`e`. Let `B` be building data of `H` over `K` and `R` its base change to `K'`, with centralizer
tori `Z` and `Z'` that are weakly induced; let `K'/K` be finite Galois of degree prime to the
degree of a finite Galois splitting field `E` of `Z` and a unit in the valuation ring of `K'`.
Let `x` and `y` be points of the two apartments such that every nonzero root filtration of `B`
at `x` and depth `r` is the preimage of the filtration of the pulled back character at `y` and
depth `e·r`, and such that `y` is fixed by coefficient conjugation. Then for `t > 0` the
preimage of `G(K')ᵐᶜ_{y,e·t}` in `G(K)` lies in `G(K)ᵐᶜ_{x,t}`. -/
def RamifiedBaseChangeGroupReflectionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (L : IntermediateField F (SeparableClosure F))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra (inertiaFixedField F) (inertiaFixedField L)]
    [FiniteDimensional F L] [ValuativeExtension F L]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B : BuildingData F H) (R : IntegerValuationBuildingData.BaseChange (valuation L) B)
    [FiniteDimensional (inertiaFixedField F) (inertiaFixedField L)]
    [IsGalois (inertiaFixedField F) (inertiaFixedField L)]
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L),
    algebraMap (inertiaFixedField F) (inertiaFixedField L) = inertiaFixedFieldMap F L j →
    ∀ {e : ℕ}, IsRamificationIndex F L e → 0 < e →
    ∀ (hT : IsTorus B.centralizer.Z) (hC : IsTorus R.buildingData.centralizer.Z),
    IsWeaklyInducedTorus F (B.centralizerTorus hT) →
    IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R.buildingData hC) →
    ∀ (E : IntermediateField (inertiaFixedField F) (SeparableClosure F))
      [FiniteDimensional (inertiaFixedField F) E] [IsGalois (inertiaFixedField F) E],
    IsSplitTorus (baseChanged (inertiaFixedField F) E B.centralizer.Z) →
    (Module.finrank (inertiaFixedField F) (inertiaFixedField L)).Coprime
      (Module.finrank (inertiaFixedField F) E) →
    ∀ (x : B.Apartment) (y : R.buildingData.Apartment),
    (∀ a : characterLattice B.S, a ≠ 0 → ∀ r : ℝ, B.apartment.filtration x a r =
      (R.buildingData.apartment.filtration y
        (characterLattice.baseChange
          (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L)) B.S a)
        ((e : ℝ) * r)).comap (rationalExtend (inertiaFixedField F) (inertiaFixedField L) H)) →
    (∀ σ : inertiaFixedField L ≃ₐ[inertiaFixedField F] inertiaFixedField L,
      RootFunctionFamily.galoisAction (inertiaFixedField F) (inertiaFixedField L) B.S H σ
        y.val = y.val) →
    IsUnit ((Module.finrank (inertiaFixedField F) (inertiaFixedField L) : ℕ) :
      (valuation L).valuationSubring) →
    ∀ {t : ℝ≥0}, 0 < t →
    (BuildingData.minimalCongruentMoyPrasad (F := L) R.buildingData hC y
        ((e : ℝ≥0) * t)).comap (rationalExtend (inertiaFixedField F) (inertiaFixedField L) H) ≤
      B.minimalCongruentMoyPrasad hT x t

open Lean Meta Elab Tactic in
set_option maxHeartbeats 400000 in
/-- Proof of `RamifiedBaseChangeGroupReflectionStatement` from
`BuildingData.comap_minimalCongruentMoyPrasad_mulDepth_le`, applied to the hypotheses of the
statement. Elaborating a definition abstracts its nested instance proofs into auxiliary lemmas,
so the hypotheses of the statement agree with the binder types of the theorem only up to proof
irrelevance inside reducible definitions (the fields `inertiaFixedField`, the base-changed group
and its building data), which the elaborator's unifier unfolds completely. The application is
therefore assigned to the goal directly and type checked by the kernel. -/
theorem ramifiedBaseChangeGroupReflection : RamifiedBaseChangeGroupReflectionStatement.{u} := by
  intro F i₁ i₂ i₃ i₄ L i₅ i₆ i₇ i₈ i₉ i₁₀ H i₁₁ B R i₁₂ i₁₃ j hj e he he₀ hT hC hWeak hWeak' E
    i₁₄ i₁₅ hE hc x y hF hy hn t ht
  run_tac withMainContext do
    let names := [`F, `i₁, `i₂, `i₃, `i₄, `L, `i₅, `i₆, `i₇, `i₈, `i₉, `i₁₀, `H, `i₁₁, `B, `R,
      `i₁₂, `i₁₃, `j, `hj, `e, `he, `he₀, `hT, `hC, `hWeak, `hWeak', `E, `i₁₄, `i₁₅, `hE, `hc,
      `x, `y, `hF, `hy, `hn, `t, `ht]
    let args ← names.toArray.mapM fun n => return (← getLocalDeclFromUserName n).toExpr
    let c ← mkConstWithLevelParams ``BuildingData.comap_minimalCongruentMoyPrasad_mulDepth_le
    (← getMainGoal).assign (mkAppN c args)

end Langlands.Geometry.Building.MaximalUnramified
