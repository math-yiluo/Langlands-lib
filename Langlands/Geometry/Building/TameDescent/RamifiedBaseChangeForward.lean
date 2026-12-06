import Langlands.Geometry.Building.TameDescent.RamifiedProductBaseChangeSquares
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadLieGradingProof
import Langlands.Geometry.Building.UnramifiedRootBlockLattice
import Langlands.Geometry.Building.UnramifiedRootBlockCoordinates
import Langlands.Geometry.Building.KPMoyPrasadGaloisRootFormula
import Langlands.Geometry.Building.KPMoyPrasadProductGeneration
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerOpenProof
import Langlands.Geometry.Building.TameDescent.RamifiedTorusReflection
import Langlands.Geometry.Building.TameDescent.RamifiedTorusMoyPrasad
import Langlands.Geometry.Building.TorusFiltration.QuotientDegreePower

/-! # Scalar extension of depth groups and Lie lattices along `F^ur → L^ur` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

section Coordinates

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

attribute [local instance high] GenericLie.instIsScalarTower

set_option maxHeartbeats 2000000 in
/-- The root-space part of the depth Lie lattice of an indivisible root `a` in block
coordinates: there is a block vector coordinate `θ` of `a` such that every element of
`Lie(𝒢_t) ∩ (𝔤_a + 𝔤_{2a})` is `θ(v)` plus the doubled-root vector coordinate of `w`, for some
`v ∈ U_{a,x,t}` and `w` in the doubled-root filtration at depth `t`. -/
theorem exists_blockVectorLie_rootBlockLie [Smooth H.X.hom] (x : B.Apartment) (t : ℝ≥0)
    (a : B.IndivisibleRoot) :
    ∃ θ : rationalPoints H → GenericLie (fixedFieldIntegers F) H,
      IsBlockVectorLie B.i a.1.val (fixedFieldIntegers F) θ ∧
      ∀ X ∈ B.moyPrasadRootBlockLie hT x a t, ∃ v ∈ B.filtration x a.1.val t,
        ∃ w ∈ B.apartment.doubleFiltration x a.1.val t,
          θ v + rootVectorLie B.i B.isMaximalSplitTorus.1.1
            (B.isMaximalSplitTorus.1.1.nsmul_ne_zero a.1.property.1 (by decide : (2 : ℕ) ≠ 0))
            (hasNoHigherRoots_two_nsmul (B.indivisibleRoot_nsmul_not_mem a))
            (fixedFieldIntegers F) w = X := by
  have hreal := fun a : B.IndivisibleRoot =>
    RelativeRoot.rootSubgroupRealization (inertiaFixedField F) H B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus a.1.val a.1.property
  choose U j hjrep hjcl _hjsmooth _hjconnected _hjunipotent _hjsplit _hjstable hjLie using hreal
  have : ∀ a, IsAffineHom (U a).X.hom := fun a => (hjcl a).isAffineHom
  have hblock := fun (a : B.IndivisibleRoot) (v : ℝ≥0) =>
    exists_rootBlockModel multipliableRootBlockModel B x a.1 (j a) (hjrep a) v
  choose N hN _hNconnected hNpts hNcong using hblock
  let D (b : B.IndivisibleRoot) : Submodule (fixedFieldIntegers F)
      (GenericLie (fixedFieldIntegers F) H) :=
    (N b t).lieLattice.map (GenericLie.map (fixedFieldIntegers F) (j b))
  have hD (b : B.IndivisibleRoot) : D b ≤ B.rootLieSpace b.1 := by
    rintro _ ⟨Z, -, rfl⟩
    exact RelativeRoot.map_mem_of_hasLieImage (fixedFieldIntegers F) (hjrep b) (hjLie b) Z
  let M := B.moyPrasadDepthModel hT x t
  have hsum := B.lieLattice_eq_minimalCongruentTorusLie_sup_iSup hT x t M.model M.smooth
    M.points_eq U j (fun b => N b t) (fun b => hN b t) (fun b => hNpts b t)
    (fun b => by simpa only [PNat.val_ofNat, Nat.cast_one] using hNcong b t 1)
  have hΛ := B.inf_rootLieSpace_eq_of_iSup D
    (B.minimalCongruentTorusLie_le_zeroWeightLieSpace hT t) hD hsum a
  obtain ⟨θ, hθ, hcoord⟩ := B.exists_blockVectorLie_of_models a.1
    (B.indivisibleRoot_nsmul_not_mem a) (hjrep a) x (N a) (hN a) (hNpts a)
  refine ⟨θ, hθ, fun X hX => ?_⟩
  have hX' : X ∈ D a := by
    rw [← hΛ]
    exact hX
  exact (hcoord t X).mp hX'

end Coordinates

end Langlands.Geometry.Building.MaximalUnramified.BuildingData

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangeForwardAffine :
    IsAffineHom (baseChanged (inertiaFixedField F) (inertiaFixedField L) H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom
    (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L)))
  infer_instance

local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "O" => fixedFieldIntegers F
local notation "O'" => fixedFieldIntegers L

namespace BuildingData

variable (B : BuildingData F H) (R : IntegerValuationBuildingData.BaseChange (valuation L) B)

attribute [local instance high] GenericLie.instIsScalarTower

set_option maxHeartbeats 1000000 in
/-- If every nonzero root filtration of `B` at `x` and depth `r` is the preimage of the
filtration of the pulled back character at `y` and depth `e·r`, then scalar extension carries
`U_{c,x,r}` into `U_{c_{K'},y,n}` for every root `c` and every `n ≤ e·r`. -/
theorem rationalExtend_mem_filtration_of_comparison (x : B.Apartment)
    (y : R.buildingData.Apartment) {e : ℕ}
    (hF : ∀ a : characterLattice B.S, a ≠ 0 → ∀ r : ℝ, B.apartment.filtration x a r =
      (R.buildingData.apartment.filtration y
        (characterLattice.baseChange (algebraBaseMap K K') B.S a) ((e : ℝ) * r)).comap
          (rationalExtend K K' H))
    {r n : ℝ≥0} (hn : n ≤ (e : ℝ≥0) * r) :
    ∀ c ∈ relativeRoots B.i, ∀ g ∈ B.filtration x c r,
      rationalExtend K K' H g ∈
        R.buildingData.filtration y (characterLattice.baseChange (algebraBaseMap K K') B.S c) n := by
  intro c hc g hg
  have h1 : rationalExtend K K' H g ∈ R.buildingData.apartment.filtration y
      (characterLattice.baseChange (algebraBaseMap K K') B.S c) ((e : ℝ) * (r : ℝ)) :=
    Subgroup.mem_comap.mp ((SetLike.ext_iff.mp (hF c hc.1 r) g).mp hg)
  have hnR : (n : ℝ) ≤ (e : ℝ) * (r : ℝ) := by exact_mod_cast hn
  exact (R.buildingData.apartment.filtration_antitone y _ hnR) h1

set_option maxHeartbeats 1000000 in
/-- **Scalar extension of depth groups.** If scalar extension carries the depth-`r` minimal
congruent subgroup of the centralizer torus into the depth-`n` one of the base change, and
every root filtration `U_{c,x,r}` into `U_{c_{K'},y,n}`, then it carries `G(K)ᵐᶜ_{x,r}` into
`G(K')ᵐᶜ_{y,n}`. -/
theorem minimalCongruentMoyPrasad_le_comap (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (hC : IsTorus R.buildingData.centralizer.Z) (y : R.buildingData.Apartment) {r n : ℝ≥0}
    (hPT : ∀ t ∈ minimalCongruentPoints F (B.centralizerTorus hT) hT r,
      rationalExtend K K' B.centralizer.Z t ∈
        minimalCongruentPoints L (BuildingData.centralizerTorus (F := L) R.buildingData hC) hC n)
    (hF : ∀ c ∈ relativeRoots B.i, ∀ g ∈ B.filtration x c r,
      rationalExtend K K' H g ∈
        R.buildingData.filtration y (characterLattice.baseChange (algebraBaseMap K K') B.S c) n) :
    B.minimalCongruentMoyPrasad hT x r ≤
      (BuildingData.minimalCongruentMoyPrasad (F := L) R.buildingData hC y n).comap
        (rationalExtend K K' H) := by
  rw [B.minimalCongruentMoyPrasad_eq_sup_iSup hT x r]
  refine sup_le ?_ (iSup_le fun b => ?_)
  · rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_comap, B.rationalExtend_centralizer_j R z]
    exact BuildingData.torusImage_le_minimalCongruentMoyPrasad (F := L) R.buildingData hC y n
      ⟨_, hPT z hz, rfl⟩
  · intro g hg
    rw [Subgroup.mem_comap, BuildingData.minimalCongruentMoyPrasad_eq_sup_iSup (F := L)
      R.buildingData hC y n]
    exact Subgroup.mem_sup_right (Subgroup.mem_iSup_of_mem
      (⟨_, R.baseChange_mem_relativeRoots b.2⟩ : relativeRoots R.buildingData.i)
      (hF b.1 b.2 g hg))

set_option maxHeartbeats 2000000 in
/-- **Scalar extension of depth Lie lattices.** If scalar extension of tangent vectors carries
the depth-`r` Lie lattice of the centralizer torus into the depth-`n` one of the base change,
and scalar extension of points carries every root filtration `U_{c,x,r}` into
`U_{c_{K'},y,n}`, then it carries `Lie(𝒢_{x,r})` into `Lie(𝒢_{y,n})`. -/
theorem baseChangeMap_mem_moyPrasadDepthLie (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (hC : IsTorus R.buildingData.centralizer.Z) (y : R.buildingData.Apartment) {r n : ℝ≥0}
    (hF : ∀ c ∈ relativeRoots B.i, ∀ g ∈ B.filtration x c r,
      rationalExtend K K' H g ∈
        R.buildingData.filtration y (characterLattice.baseChange (algebraBaseMap K K') B.S c) n)
    (hdT : ∀ Z ∈ minimalCongruentLie F (B.centralizerTorus hT) hT r,
      GenericLie.baseChangeMap O O' K' B.centralizer.Z Z ∈
        minimalCongruentLie L (BuildingData.centralizerTorus (F := L) R.buildingData hC) hC n)
    {X : GenericLie O H} (hX : X ∈ B.moyPrasadDepthLie hT x r) :
    GenericLie.baseChangeMap O O' K' H X ∈
      BuildingData.moyPrasadDepthLie (F := L) R.buildingData hC y n := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have : Smooth (baseChanged K K' H).X.hom := R.isConnectedReductive.smooth
  let M := B.moyPrasadDepthModel hT x r
  have hgr := (unramifiedMoyPrasadLieGrading F H B hT x r M.model M.smooth M.points_eq).2
  have hX' : X ∈ M.model.lieLattice := hX
  rw [hgr] at hX'
  obtain ⟨X₀, hX₀, X₁, hX₁, rfl⟩ := Submodule.mem_sup.mp hX'
  rw [map_add]
  refine add_mem ?_ ?_
  · obtain ⟨Z, hZ, rfl⟩ := hX₀
    have h := GenericLie.baseChangeMap_map O O' K' B.centralizer.j Z
    refine (congrArg (· ∈ BuildingData.moyPrasadDepthLie (F := L) R.buildingData hC y n) h).mpr ?_
    exact BuildingData.minimalCongruentTorusLie_le_moyPrasadDepthLie (F := L) R.buildingData hC y n
      ⟨_, hdT Z hZ, rfl⟩
  · refine Submodule.iSup_induction _
      (motive := fun X₁ => GenericLie.baseChangeMap O O' K' H X₁ ∈
        BuildingData.moyPrasadDepthLie (F := L) R.buildingData hC y n) hX₁ ?_ ?_ ?_
    · intro a Y hY
      obtain ⟨θ, hθ, hcoord⟩ := B.exists_blockVectorLie_rootBlockLie hT x r a
      obtain ⟨v, hv, w, hw, rfl⟩ := hcoord Y hY
      obtain ⟨θ', hθ', -⟩ := BuildingData.exists_blockVectorLie_rootBlockLie (F := L)
        R.buildingData hC y n (B.baseChangeRoot R a)
      have hvr : v ∈ rootGroupPoints B.i a.1.val := B.filtration_le_rootGroup x _ _ hv
      have hhigh := B.indivisibleRoot_nsmul_not_mem a
      have h2high : HasNoHigherRoots B.i (2 • a.1.val) := hasNoHigherRoots_two_nsmul hhigh
      have hv' : rationalExtend K K' H v ∈
          R.buildingData.filtration y (B.baseChangeRoot R a).1.val n :=
        hF a.1.val a.1.2 v hv
      by_cases h2 : 2 • a.1.val ∈ relativeRoots B.i
      · have hw2 : w ∈ B.filtration x (2 • a.1.val) r := by
          have h := B.apartment.doubleFiltration_of_mem x a.1.val (r : ℝ) h2
          exact (SetLike.ext_iff.mp h w).mp hw
        have hwr : w ∈ rootGroupPoints B.i (2 • a.1.val) := B.filtration_le_rootGroup x _ _ hw2
        have h2' : 2 • (B.baseChangeRoot R a).1.val ∈ relativeRoots R.buildingData.i :=
          (B.two_smul_baseChangeRoot_mem_iff R a).mpr h2
        have hw' : rationalExtend K K' H w ∈ R.buildingData.apartment.doubleFiltration y
            (B.baseChangeRoot R a).1.val (n : ℝ) := by
          have h := R.buildingData.apartment.doubleFiltration_of_mem y
            (B.baseChangeRoot R a).1.val (n : ℝ) h2'
          exact (SetLike.ext_iff.mp h _).mpr
            (B.rationalExtend_mem_filtration_two_smul R x y a hF h2 hw2)
        have e1 := R.blockVectorLie_eq O O' a.1.property.1 h2high hθ hθ' hvr
        have e2 := R.rootVectorLie_eq O O'
          (B.isMaximalSplitTorus.1.1.nsmul_ne_zero a.1.property.1 (by decide : (2 : ℕ) ≠ 0))
          h2high
          (R.buildingData.isMaximalSplitTorus.1.1.nsmul_ne_zero (B.baseChangeRoot R a).1.property.1
            (by decide : (2 : ℕ) ≠ 0))
          (hasNoHigherRoots_two_nsmul
            (BuildingData.indivisibleRoot_nsmul_not_mem (F := L) R.buildingData
              (B.baseChangeRoot R a)))
          (B.two_smul_baseChangeRoot_val R a) hwr
        rw [map_add, e1, e2]
        exact (BuildingData.blockVectorLie_add_mem_moyPrasadRootBlockLie (F := L) R.buildingData
          hC y (B.baseChangeRoot R a) n hθ' hv' hw').1
      · have hw1 : w = 1 := by
          have h := B.apartment.doubleFiltration_of_not_mem x a.1.val (r : ℝ) h2
          exact Subgroup.mem_bot.mp ((SetLike.ext_iff.mp h w).mp hw)
        subst hw1
        have hwr : (1 : rationalPoints H) ∈ rootGroupPoints B.i (2 • a.1.val) := one_mem _
        have e1 := R.blockVectorLie_eq O O' a.1.property.1 h2high hθ hθ' hvr
        have e2 := R.rootVectorLie_eq O O'
          (B.isMaximalSplitTorus.1.1.nsmul_ne_zero a.1.property.1 (by decide : (2 : ℕ) ≠ 0))
          h2high
          (R.buildingData.isMaximalSplitTorus.1.1.nsmul_ne_zero (B.baseChangeRoot R a).1.property.1
            (by decide : (2 : ℕ) ≠ 0))
          (hasNoHigherRoots_two_nsmul
            (BuildingData.indivisibleRoot_nsmul_not_mem (F := L) R.buildingData
              (B.baseChangeRoot R a)))
          (B.two_smul_baseChangeRoot_val R a) hwr
        rw [map_add, e1, e2]
        exact (BuildingData.blockVectorLie_add_mem_moyPrasadRootBlockLie (F := L) R.buildingData
          hC y (B.baseChangeRoot R a) n hθ' hv' (by rw [map_one]; exact one_mem _)).1
    · rw [map_zero]
      exact zero_mem _
    · intro Y Z hY hZ
      rw [map_add]
      exact add_mem hY hZ

end BuildingData

end Langlands.Geometry.Building.MaximalUnramified

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1200000 in
/-- The differential of multiplication by `n` on a torus is multiplication by `n`. -/
theorem genericLie_map_natCast_zsmul_id (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine T.X.left]
    (n : ℕ)
    (X : GenericLie (fixedFieldIntegers F) T.toGrp) :
    GenericLie.map (fixedFieldIntegers F) (CommGroupScheme.groupHom ((n : ℤ) • 𝟙 T)) X =
      n • X := by
  apply (GenericLie.equiv (fixedFieldIntegers F) T.toGrp).injective
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [GenericLie.map_apply, LinearEquiv.apply_symm_apply, map_nsmul]
  exact point_comp_degree F T n (GenericLie.equiv (fixedFieldIntegers F) T.toGrp X).toMul.val

end Langlands.Geometry.Building

namespace Langlands.Geometry.Building.MaximalUnramified

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : IntermediateField F (SeparableClosure F))
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]
  [FiniteDimensional F L] [ValuativeExtension F L]
  (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)

local notation "K" => inertiaFixedField F
local notation "K'" => inertiaFixedField L
local notation "O" => fixedFieldIntegers F
local notation "O'" => fixedFieldIntegers L
local notation "T'" X => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (baseMap K K')) X

set_option maxHeartbeats 4000000 in
include j in
/-- **Scalar extension of torus Lie lattices.** Let `T` be a torus over `K` with an induced
power factorization `D` whose induced torus stays induced over `K'`, and `e` the ramification
index of `L/F`. Scalar extension of tangent vectors carries the depth-`r` Lie lattice of `T`
into the depth-`n` Lie lattice of `T_{K'}` for `r > 0` and `n ≤ e·r`. -/
theorem torusLieExtend_mem_minimalCongruentLie
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ}
    (he : IsRamificationIndex F L e) (he₀ : 0 < e)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left] [IsAffine (T' T).X.left]
    (hT : IsTorus T.toGrp) (hT' : IsTorus (T' T).toGrp)
    (D : WeaklyInducedFactorization F T) [IsAffine D.induced.X.left]
    [IsAffine (T' D.induced).X.left] (hU' : IsInducedTorus (T' D.induced))
    {r n : ℝ≥0} (hr : 0 < r) (hn : n ≤ (e : ℝ≥0) * r) {X : GenericLie O T.toGrp}
    (hX : X ∈ minimalCongruentLie F T hT r) :
    torusLieExtend F L T X ∈ minimalCongruentLie L (T' T) hT' n := by
  have hU := D.isInduced
  have hc : (0 : ℝ≥0) < (e : ℝ≥0) := by exact_mod_cast he₀
  let D' := WeaklyInducedFactorization.baseChangeOfInduced F L j D hU'
  have hD' : IsAffine D'.induced.X.left := ‹IsAffine (T' D.induced).X.left›
  have h1 : GenericLie.map O (CommGroupScheme.groupHom D.inclusion) X ∈
      minimalCongruentLie F D.induced hU.isTorus r :=
    map_minimalCongruentLie_le F T hT hU.isTorus D.inclusion r (Submodule.mem_map_of_mem hX)
  have h2 := map_mem_minimalCongruentLie_of_relationTransport D.induced (T' D.induced) hU hU' hc
    (torusRationalExtend F L D.induced) (torusLieExtend F L D.induced)
    (fun _ _ _ h => torusMoyPrasadCharacterRelation_ramified F L j hj he he₀ D.induced
      D.isInduced.isTorus h) hr h1
  have h3 := minimalCongruentLie_antitone L (T' D.induced) hU'.isTorus hn h2
  have e4 := WeaklyInducedFactorization.torusLieExtend_baseChangeOfInduced F L j T D hU' X
  have h4 : GenericLie.map O' (CommGroupScheme.groupHom D'.inclusion) (torusLieExtend F L T X) ∈
      minimalCongruentLie L D'.induced hU'.isTorus n :=
    (congrArg (· ∈ minimalCongruentLie L (T' D.induced) hU'.isTorus n) e4).mp h3
  have h5 := map_minimalCongruentLie_le L D'.induced hU'.isTorus hT' D'.transfer n
    (Submodule.mem_map_of_mem h4)
  have hcomp : CommGroupScheme.groupHom D'.inclusion ≫ CommGroupScheme.groupHom D'.transfer =
      CommGroupScheme.groupHom (((D'.degree : ℕ) : ℤ) • 𝟙 (T' T)) :=
    congrArg CommGroupScheme.groupHom D'.composite
  have e5 : GenericLie.map O' (CommGroupScheme.groupHom D'.transfer)
      (GenericLie.map O' (CommGroupScheme.groupHom D'.inclusion) (torusLieExtend F L T X)) =
      ((D'.degree : O') • torusLieExtend F L T X) :=
    (GenericLie.map_comp (R := O') _ _ _).symm.trans
      ((congrArg (fun f => GenericLie.map O' f (torusLieExtend F L T X)) hcomp).trans
        ((genericLie_map_natCast_zsmul_id L (T' T) D'.degree (torusLieExtend F L T X)).trans
          (Nat.cast_smul_eq_nsmul O' D'.degree (torusLieExtend F L T X)).symm))
  have h6 : ((D'.degree : O') • torusLieExtend F L T X) ∈ minimalCongruentLie L (T' T) hT' n :=
    (congrArg (· ∈ minimalCongruentLie L (T' T) hT' n) e5).mp h5
  exact (Submodule.smul_mem_iff_of_isUnit _
    (isUnit_natCast_fixedFieldIntegers_of_coprime L D'.degree D'.coprime)).mp h6

end Langlands.Geometry.Building.MaximalUnramified

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L : IntermediateField F (SeparableClosure F)}
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]
  [FiniteDimensional F L] [ValuativeExtension F L]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangeForwardFieldAffine :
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

namespace BuildingData

variable (B : BuildingData F H) (R : IntegerValuationBuildingData.BaseChange (valuation L) B)

set_option maxHeartbeats 4000000 in
/-- **Scalar extension of depth groups and Lie lattices along `F^ur → L^ur`.** Let `K'/K` be
finite Galois of degree prime to the degree of a finite Galois splitting field `E` of the
centralizer torus `Z` of `B`, with `Z` and its base change weakly induced, `D` an induced power
factorization of `Z` whose induced torus stays induced over `K'`, and `e` the ramification
index of `L/F`. Let `x` and `y` be points of the two apartments such that every nonzero root
filtration of `B` at `x` and depth `r` is the preimage of the filtration of the pulled back
character at `y` and depth `e·r`. Then for `r > 0` and `n ≤ e·r`, scalar extension carries
`G(K)ᵐᶜ_{x,r}` into `G(K')ᵐᶜ_{y,n}` and `Lie(𝒢_{x,r})` into `Lie(𝒢_{y,n})`. -/
theorem baseChange_forward [FiniteDimensional K K'] [IsGalois K K']
    (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ} (he : IsRamificationIndex F L e)
    (he₀ : 0 < e) (hT : IsTorus B.centralizer.Z) (hC : IsTorus R.buildingData.centralizer.Z)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
    (hWeak' : IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R.buildingData hC))
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (hE : IsSplitTorus (baseChanged K E B.centralizer.Z))
    (hc : (Module.finrank K K').Coprime (Module.finrank K E))
    (D : WeaklyInducedFactorization F (B.centralizerTorus hT)) [IsAffine D.induced.X.left]
    [IsAffine (T' D.induced).X.left] (hU' : IsInducedTorus (T' D.induced))
    (x : B.Apartment) (y : R.buildingData.Apartment)
    (hF : ∀ a : characterLattice B.S, a ≠ 0 → ∀ r : ℝ, B.apartment.filtration x a r =
      (R.buildingData.apartment.filtration y
        (characterLattice.baseChange (algebraBaseMap K K') B.S a) ((e : ℝ) * r)).comap
          (rationalExtend K K' H))
    {r n : ℝ≥0} (hr : 0 < r) (hn : n ≤ (e : ℝ≥0) * r) :
    B.minimalCongruentMoyPrasad hT x r ≤
        (BuildingData.minimalCongruentMoyPrasad (F := L) R.buildingData hC y n).comap
          (rationalExtend K K' H) ∧
      ∀ X ∈ B.moyPrasadDepthLie hT x r, GenericLie.baseChangeMap O O' K' H X ∈
        BuildingData.moyPrasadDepthLie (F := L) R.buildingData hC y n := by
  have hroots := B.rationalExtend_mem_filtration_of_comparison R x y hF hn
  have : IsAffine (T' (B.centralizerTorus hT)).X.left :=
    (inferInstance : IsAffine (BuildingData.centralizerTorus (F := L) R.buildingData hC).X.left)
  have hrefl := comap_minimalCongruentPoints_mulDepth_of_coprime F L j hj he he₀
    (B.centralizerTorus hT) hT hC hWeak hWeak' E hE hc hr
  have hPT : ∀ t ∈ minimalCongruentPoints F (B.centralizerTorus hT) hT r,
      rationalExtend K K' B.centralizer.Z t ∈
        minimalCongruentPoints L (BuildingData.centralizerTorus (F := L) R.buildingData hC) hC n :=
    fun z hz => minimalCongruentPoints_antitone L _ hC hn
      (Subgroup.mem_comap.mp ((SetLike.ext_iff.mp hrefl z).mpr hz))
  have hdT : ∀ Z ∈ minimalCongruentLie F (B.centralizerTorus hT) hT r,
      GenericLie.baseChangeMap O O' K' B.centralizer.Z Z ∈
        minimalCongruentLie L (BuildingData.centralizerTorus (F := L) R.buildingData hC) hC n :=
    fun Z hZ => torusLieExtend_mem_minimalCongruentLie F L j hj he he₀ (B.centralizerTorus hT)
      hT hC D hU' hr hn hZ
  exact ⟨B.minimalCongruentMoyPrasad_le_comap R hT x hC y hPT hroots,
    fun X hX => B.baseChangeMap_mem_moyPrasadDepthLie R hT x hC y hroots hdT hX⟩

end BuildingData

set_option maxHeartbeats 4000000 in
/-- Scalar extension of depth groups and Lie lattices along the maximal unramified fields
`K → K'` of a finite extension `L/F` of non-archimedean local fields with ramification index
`e > 0`. Let `B` be building data of `H` over `K` and `R` its base change to `K'`, with
centralizer tori `Z` and `Z'` that are weakly induced; let `K'/K` be finite Galois of degree prime
to the degree of a finite Galois splitting field `E` of `Z`, and let `D` be an induced power
factorization of `Z` whose induced torus stays induced over `K'`. Let `x` and `y` be points of
the two apartments such that every nonzero root filtration of `B` at `x` and depth `r` is the
preimage of the filtration of the pulled back character at `y` and depth `e·r`. Then for
`r > 0` and `n ≤ e·r`, the scalar extension maps `H(K) → H(K')` and
`Lie(H) → Lie(H_{K'})` carry `G(K)ᵐᶜ_{x,r}` into `G(K')ᵐᶜ_{y,n}` and `Lie(𝒢_{x,r})` into
`Lie(𝒢_{y,n})`. -/
def RamifiedBaseChangeForwardStatement : Prop :=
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
    ∀ (D : WeaklyInducedFactorization F (B.centralizerTorus hT)) [IsAffine D.induced.X.left]
      [IsAffine (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
        (baseMap (inertiaFixedField F) (inertiaFixedField L))) D.induced).X.left],
    IsInducedTorus (CategoryTheory.Functor.obj (CommGroupScheme.baseChange
        (baseMap (inertiaFixedField F) (inertiaFixedField L))) D.induced) →
    ∀ (x : B.Apartment) (y : R.buildingData.Apartment),
    (∀ a : characterLattice B.S, a ≠ 0 → ∀ r : ℝ, B.apartment.filtration x a r =
      (R.buildingData.apartment.filtration y
        (characterLattice.baseChange
          (algebraBaseMap (inertiaFixedField F) (inertiaFixedField L)) B.S a)
        ((e : ℝ) * r)).comap (rationalExtend (inertiaFixedField F) (inertiaFixedField L) H)) →
    ∀ {r n : ℝ≥0}, 0 < r → n ≤ (e : ℝ≥0) * r →
    B.minimalCongruentMoyPrasad hT x r ≤
        (BuildingData.minimalCongruentMoyPrasad (F := L) R.buildingData hC y n).comap
          (rationalExtend (inertiaFixedField F) (inertiaFixedField L) H) ∧
      ∀ X ∈ B.moyPrasadDepthLie hT x r,
        GenericLie.baseChangeMap (fixedFieldIntegers F) (fixedFieldIntegers L)
          (inertiaFixedField L) H X ∈
        BuildingData.moyPrasadDepthLie (F := L) R.buildingData hC y n

open Lean Meta Elab Tactic in
set_option maxHeartbeats 400000 in
/-- Proof of `RamifiedBaseChangeForwardStatement` from `BuildingData.baseChange_forward`,
applied to the hypotheses of the statement. Elaborating a definition abstracts its nested
instance proofs into auxiliary lemmas, so the hypotheses of the statement agree with the binder
types of the theorem only up to proof irrelevance inside reducible definitions, which the
elaborator's unifier unfolds completely. The application is therefore assigned to the goal
directly and type checked by the kernel. -/
theorem ramifiedBaseChangeForward : RamifiedBaseChangeForwardStatement.{u} := by
  intro F i₁ i₂ i₃ i₄ L i₅ i₆ i₇ i₈ i₉ i₁₀ H i₁₁ B R i₁₂ i₁₃ j hj e he he₀ hT hC hWeak hWeak' E
    i₁₄ i₁₅ hE hc D i₁₆ i₁₇ hU' x y hF r n hr hn
  run_tac withMainContext do
    let names := [`F, `i₁, `i₂, `i₃, `i₄, `L, `i₅, `i₆, `i₇, `i₈, `i₉, `i₁₀, `H, `i₁₁, `B, `R,
      `i₁₂, `i₁₃, `j, `hj, `e, `he, `he₀, `hT, `hC, `hWeak, `hWeak', `E, `i₁₄, `i₁₅, `hE, `hc,
      `D, `i₁₆, `i₁₇, `hU', `x, `y, `hF, `r, `n, `hr, `hn]
    let args ← names.toArray.mapM fun n => return (← getLocalDeclFromUserName n).toExpr
    let c ← mkConstWithLevelParams ``BuildingData.baseChange_forward
    (← getMainGoal).assign (mkAppN c args)

end Langlands.Geometry.Building.MaximalUnramified
