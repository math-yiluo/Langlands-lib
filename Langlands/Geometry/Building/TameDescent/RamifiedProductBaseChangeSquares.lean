import Langlands.Geometry.Building.TameDescent.RamifiedProductBaseChange

/-! # Product Moy–Prasad comparisons commute with ramified scalar extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building.IntegerValuationBuildingData.BaseChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {v : Valuation k (WithZero (Multiplicative ℤ))} {w : Valuation K (WithZero (Multiplicative ℤ))}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangeSquaresAffine : IsAffineHom (baseChanged k K H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom (algebraBaseMap k K))
  infer_instance

variable {B : IntegerValuationBuildingData v H} (R : B.BaseChange w)

/-- The pullback of twice a character is twice its pullback. -/
theorem two_smul_baseChange (a : characterLattice B.S) :
    (2 • characterLattice.baseChange (algebraBaseMap k K) B.S a :
        characterLattice R.buildingData.S) =
      characterLattice.baseChange (algebraBaseMap k K) B.S (2 • a) :=
  (map_nsmul _ 2 a).symm

end Langlands.Geometry.Building.IntegerValuationBuildingData.BaseChange

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra (inertiaFixedField F) (inertiaFixedField L)]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

set_option synthInstance.maxHeartbeats 200000 in
private local instance ramifiedSquaresAffine :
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

theorem two_smul_baseChangeRoot_val (a : B.IndivisibleRoot) :
    2 • (B.baseChangeRoot R a).1.val =
      characterLattice.baseChange (algebraBaseMap K K') B.S (2 • a.1.val) :=
  R.two_smul_baseChange a.1.val

/-- Scalar extension of tangent vectors carries the depth-`s` root block lattice of `a` into
the depth-`m` root block lattice of its pullback, once it carries the depth-`s` Lie lattice
into the depth-`m` one. -/
theorem baseChangeMap_mem_moyPrasadRootBlockLie (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (hC : IsTorus R.buildingData.centralizer.Z) (y : R.buildingData.Apartment)
    (a : B.IndivisibleRoot) {s m : ℝ≥0}
    (hLs : ∀ X ∈ B.moyPrasadDepthLie hT x s, GenericLie.baseChangeMap O O' K' H X ∈
      BuildingData.moyPrasadDepthLie (F := L) R.buildingData hC y m)
    {Z : GenericLie O H} (hZ : Z ∈ B.moyPrasadRootBlockLie hT x a s) :
    GenericLie.baseChangeMap O O' K' H Z ∈
      BuildingData.moyPrasadRootBlockLie (F := L) R.buildingData hC y (B.baseChangeRoot R a) m :=
  Submodule.mem_inf.mpr ⟨hLs Z (Submodule.mem_inf.mp hZ).1,
    B.baseChangeMap_mem_rootLieSpace R a (Submodule.mem_inf.mp hZ).2⟩

/-- Scalar extension of points carries the depth-`r` filtration of `2a` into the depth-`n`
filtration of twice the pullback of `a`, once it carries the depth-`r` root filtrations into
the depth-`n` ones. -/
theorem rationalExtend_mem_filtration_two_smul (x : B.Apartment) (y : R.buildingData.Apartment)
    (a : B.IndivisibleRoot) {r n : ℝ≥0}
    (hF : ∀ c ∈ relativeRoots B.i, ∀ g ∈ B.filtration x c r,
      rationalExtend K K' H g ∈
        R.buildingData.filtration y (characterLattice.baseChange (algebraBaseMap K K') B.S c) n)
    (h2 : 2 • a.1.val ∈ relativeRoots B.i) {g : rationalPoints H}
    (hg : g ∈ B.filtration x (2 • a.1.val) r) :
    rationalExtend K K' H g ∈ R.buildingData.filtration y (2 • (B.baseChangeRoot R a).1.val) n := by
  rw [B.two_smul_baseChangeRoot_val R a]
  exact hF _ h2 g hg

set_option maxHeartbeats 1000000 in
/-- Scalar extension of tangent vectors carries the doubled-root vector coordinate of a point
of the root group of `2a` to the doubled-root vector coordinate of its scalar extension, for
the pullback of `a`. -/
theorem baseChangeMap_moyPrasadDoubleVectorLie (a : B.IndivisibleRoot) {g : rationalPoints H}
    (hg : g ∈ rootGroupPoints B.i (2 • a.1.val)) :
    GenericLie.baseChangeMap O O' K' H (B.moyPrasadDoubleVectorLie a g) =
      BuildingData.moyPrasadDoubleVectorLie (F := L) R.buildingData (B.baseChangeRoot R a)
        (rationalExtend K K' H g) := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have : Smooth (baseChanged K K' H).X.hom := R.isConnectedReductive.smooth
  have h := R.rootVectorLie_eq O O'
    (B.isMaximalSplitTorus.1.1.nsmul_ne_zero a.1.property.1 (by decide : (2 : ℕ) ≠ 0))
    (hasNoHigherRoots_two_nsmul (B.rootBlock_noHigherMultiples a))
    (R.buildingData.isMaximalSplitTorus.1.1.nsmul_ne_zero (B.baseChangeRoot R a).1.property.1
      (by decide : (2 : ℕ) ≠ 0))
    (hasNoHigherRoots_two_nsmul
      (BuildingData.rootBlock_noHigherMultiples (F := L) R.buildingData (B.baseChangeRoot R a)))
    (B.two_smul_baseChangeRoot_val R a) hg
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- For a nonmultipliable indivisible root `a`, the specified comparisons on the root blocks
of `a` and of its pullback commute with scalar extension of points and tangent vectors,
provided scalar extension carries the depth-`s` root block lattice of `a` into the depth-`m`
one of its pullback. -/
theorem baseChange_rootHom_commutes_of_nonmultipliable (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (hC : IsTorus R.buildingData.centralizer.Z)
    (y : R.buildingData.Apartment) (a : B.IndivisibleRoot)
    (ha2 : 2 • a.1.val ∉ relativeRoots B.i) {r s n m : ℝ≥0}
    (hL : ∀ Z ∈ B.moyPrasadRootBlockLie hT x a s, GenericLie.baseChangeMap O O' K' H Z ∈
      BuildingData.moyPrasadRootBlockLie (F := L) R.buildingData hC y (B.baseChangeRoot R a) m)
    {ρ : B.MoyPrasadRootHom hT x a r s}
    {ρ' : BuildingData.MoyPrasadRootHom (F := L) R.buildingData hC y (B.baseChangeRoot R a) n m}
    (hρ : B.IsMoyPrasadRootHom hT x a ρ)
    (hρ' : BuildingData.IsMoyPrasadRootHom (F := L) R.buildingData hC y
      (B.baseChangeRoot R a) ρ') :
    MoyPrasadHom.Commutes (rationalExtend K K' H) (GenericLie.baseChangeMap O O' K' H) ρ ρ' := by
  have ha2' : 2 • (B.baseChangeRoot R a).1.val ∉ relativeRoots R.buildingData.i :=
    fun h => ha2 ((B.two_smul_baseChangeRoot_mem_iff R a).mp h)
  refine moyPrasadRootHom_commutes_of_nonmultipliable B hT x R.buildingData hC y
    (rationalExtend K K' H) (GenericLie.baseChangeMap O O' K' H) a (B.baseChangeRoot R a)
    ha2 ha2' ?_ hL hρ hρ'
  intro _ _ hhigh hhigh' g hg
  exact R.rootVectorLie_eq O O' _ hhigh _ hhigh' rfl hg

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- For a multipliable indivisible root `a`, the specified comparisons on the root blocks of
`a` and of its pullback commute with scalar extension of points and tangent vectors, provided
scalar extension carries the depth-`r` filtrations of `a` and `2a` into the depth-`n`
filtrations of their pullbacks and the depth-`s` root block lattice of `a` into the depth-`m`
one of its pullback, for `r ≤ s ≤ 2r` and `n ≤ m ≤ 2n`. -/
theorem baseChange_rootHom_commutes_of_multipliable (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (hC : IsTorus R.buildingData.centralizer.Z)
    (y : R.buildingData.Apartment) (a : B.IndivisibleRoot)
    (ha2 : 2 • a.1.val ∈ relativeRoots B.i) {r s n m : ℝ≥0} (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hnm : n ≤ m) (hm : m ≤ 2 * n)
    (hPa : ∀ g ∈ B.filtration x a.1.val r,
      rationalExtend K K' H g ∈ R.buildingData.filtration y (B.baseChangeRoot R a).1.val n)
    (hP2 : ∀ g ∈ B.filtration x (2 • a.1.val) r,
      rationalExtend K K' H g ∈
        R.buildingData.filtration y (2 • (B.baseChangeRoot R a).1.val) n)
    (hL : ∀ Z ∈ B.moyPrasadRootBlockLie hT x a s, GenericLie.baseChangeMap O O' K' H Z ∈
      BuildingData.moyPrasadRootBlockLie (F := L) R.buildingData hC y (B.baseChangeRoot R a) m)
    {ρ : B.MoyPrasadRootHom hT x a r s}
    {ρ' : BuildingData.MoyPrasadRootHom (F := L) R.buildingData hC y (B.baseChangeRoot R a) n m}
    (hρ : B.IsMoyPrasadRootHom hT x a ρ)
    (hρ' : BuildingData.IsMoyPrasadRootHom (F := L) R.buildingData hC y
      (B.baseChangeRoot R a) ρ') :
    MoyPrasadHom.Commutes (rationalExtend K K' H) (GenericLie.baseChangeMap O O' K' H) ρ ρ' := by
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  have ha2' : 2 • (B.baseChangeRoot R a).1.val ∈ relativeRoots R.buildingData.i :=
    (B.two_smul_baseChangeRoot_mem_iff R a).mpr ha2
  refine moyPrasadRootHom_commutes_of_multipliable B hT x R.buildingData hC y
    (rationalExtend K K' H) (GenericLie.baseChangeMap O O' K' H) a (B.baseChangeRoot R a)
    ha2 ha2' ?_ (fun g hg => B.baseChangeMap_moyPrasadDoubleVectorLie R a hg)
    hrs hs hnm hm hPa hP2 hL hρ hρ'
  intro θ θ' hθ hθ' v hv
  exact R.blockVectorLie_eq O O' a.1.property.1
    (hasNoHigherRoots_two_nsmul (B.rootBlock_noHigherMultiples a)) hθ hθ' hv

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The specified comparisons on the root blocks of `a` and of its pullback commute with
scalar extension of points and tangent vectors, provided scalar extension carries the
depth-`r` root filtrations into the depth-`n` ones and the depth-`s` Lie lattice into the
depth-`m` one, for `r ≤ s ≤ 2r` and `n ≤ m ≤ 2n`. -/
theorem baseChange_rootHom_commutes (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (hC : IsTorus R.buildingData.centralizer.Z) (y : R.buildingData.Apartment)
    (a : B.IndivisibleRoot) {r s n m : ℝ≥0} (hrs : r ≤ s) (hs : s ≤ 2 * r) (hnm : n ≤ m)
    (hm : m ≤ 2 * n)
    (hF : ∀ c ∈ relativeRoots B.i, ∀ g ∈ B.filtration x c r,
      rationalExtend K K' H g ∈
        R.buildingData.filtration y (characterLattice.baseChange (algebraBaseMap K K') B.S c) n)
    (hLs : ∀ X ∈ B.moyPrasadDepthLie hT x s, GenericLie.baseChangeMap O O' K' H X ∈
      BuildingData.moyPrasadDepthLie (F := L) R.buildingData hC y m)
    {ρ : B.MoyPrasadRootHom hT x a r s}
    {ρ' : BuildingData.MoyPrasadRootHom (F := L) R.buildingData hC y (B.baseChangeRoot R a) n m}
    (hρ : B.IsMoyPrasadRootHom hT x a ρ)
    (hρ' : BuildingData.IsMoyPrasadRootHom (F := L) R.buildingData hC y
      (B.baseChangeRoot R a) ρ') :
    MoyPrasadHom.Commutes (rationalExtend K K' H) (GenericLie.baseChangeMap O O' K' H) ρ ρ' := by
  by_cases ha2 : 2 • a.1.val ∈ relativeRoots B.i
  · exact B.baseChange_rootHom_commutes_of_multipliable R hT x hC y a ha2 hrs hs hnm hm
      (hF a.1.val a.1.2) (fun g hg => B.rationalExtend_mem_filtration_two_smul R x y a hF ha2 hg)
      (fun Z hZ => B.baseChangeMap_mem_moyPrasadRootBlockLie R hT x hC y a hLs hZ) hρ hρ'
  · exact B.baseChange_rootHom_commutes_of_nonmultipliable R hT x hC y a ha2
      (fun Z hZ => B.baseChangeMap_mem_moyPrasadRootBlockLie R hT x hC y a hLs hZ) hρ hρ'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Scalar extension of points carries the depth-`r` root block subgroup of `a` into the
depth-`n` root block subgroup of its pullback, once it carries the depth-`r` root
filtrations into the depth-`n` ones. -/
theorem rationalExtend_mem_rootBlockSubgroup (x : B.Apartment) (y : R.buildingData.Apartment)
    (a : B.IndivisibleRoot) {r n : ℝ≥0}
    (hF : ∀ c ∈ relativeRoots B.i, ∀ g ∈ B.filtration x c r,
      rationalExtend K K' H g ∈
        R.buildingData.filtration y (characterLattice.baseChange (algebraBaseMap K K') B.S c) n)
    {g : rationalPoints H} (hg : g ∈ B.rootBlockSubgroup x r a.1) :
    rationalExtend K K' H g ∈
      BuildingData.rootBlockSubgroup (F := L) R.buildingData y n (B.baseChangeRoot R a).1 :=
  Subgroup.mem_comap.mp (B.rootBlockSubgroup_le_comap x R.buildingData y (rationalExtend K K' H)
    a.1 (B.baseChangeRoot R a).1 (B.two_smul_baseChangeRoot_mem_iff R a) (hF a.1.val a.1.2)
    (fun h2 _ hv => B.rationalExtend_mem_filtration_two_smul R x y a hF h2 hv) hg)

/-- Scalar extension of points commutes with the inclusion of the centralizer of the maximal
split torus. -/
theorem rationalExtend_centralizer_j (t : rationalPoints B.centralizer.Z) :
    rationalExtend K K' H (rationalPoints.map B.centralizer.j t) =
      rationalPoints.map R.buildingData.centralizer.j (rationalExtend K K' B.centralizer.Z t) :=
  rationalExtend_map K K' B.centralizer.j t

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
/-- The specified product comparisons of `B` at depths `(r, s)` and of its base change at
depths `(n, m)` commute on representatives (`MoyPrasadHom.Commutes`) with scalar extension of
points and tangent vectors, provided scalar extension carries the depth-`r` group into the
depth-`n` group (`hJ`), the depth-`r` and depth-`s` Lie lattices into the depth-`n` and
depth-`m` ones (`hLr`, `hLs`), and the depth-`r` root filtrations of `B` into the depth-`n`
ones of the base change (`hF`), carries the depth-`r` minimal congruent points and Lie lattice
of the centralizer torus into the depth-`n` ones of its base change (`hPT`, `hdT`), and
commutes with the weakly induced comparisons of the two centralizer tori (`hTsq`). -/
theorem baseChange_productHom_commutes (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (hC : IsTorus R.buildingData.centralizer.Z) (y : R.buildingData.Apartment)
    {r s n m : ℝ≥0} {hr : 0 < r} {hrs : r ≤ s} {hs : s ≤ 2 * r}
    {hn : 0 < n} {hnm : n ≤ m} {hm : m ≤ 2 * n}
    {hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT)}
    {hWeak' : IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R.buildingData hC)}
    {φ : B.UnramifiedMoyPrasadHom hT x r s}
    {ψ : BuildingData.UnramifiedMoyPrasadHom (F := L) R.buildingData hC y n m}
    (hφ : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ)
    (hψ : BuildingData.IsMoyPrasadProductHom (F := L) R.buildingData hC y hn hnm hm hWeak' ψ)
    (hJ : ∀ g ∈ B.minimalCongruentMoyPrasad hT x r, rationalExtend K K' H g ∈
      BuildingData.minimalCongruentMoyPrasad (F := L) R.buildingData hC y n)
    (hLr : ∀ X ∈ B.moyPrasadDepthLie hT x r, GenericLie.baseChangeMap O O' K' H X ∈
      BuildingData.moyPrasadDepthLie (F := L) R.buildingData hC y n)
    (hLs : ∀ X ∈ B.moyPrasadDepthLie hT x s, GenericLie.baseChangeMap O O' K' H X ∈
      BuildingData.moyPrasadDepthLie (F := L) R.buildingData hC y m)
    (hF : ∀ c ∈ relativeRoots B.i, ∀ g ∈ B.filtration x c r,
      rationalExtend K K' H g ∈
        R.buildingData.filtration y (characterLattice.baseChange (algebraBaseMap K K') B.S c) n)
    (hPT : ∀ t ∈ minimalCongruentPoints F (B.centralizerTorus hT) hT r,
      rationalExtend K K' B.centralizer.Z t ∈
        minimalCongruentPoints L (BuildingData.centralizerTorus (F := L) R.buildingData hC) hC n)
    (hdT : ∀ Z ∈ minimalCongruentLie F (B.centralizerTorus hT) hT r,
      GenericLie.baseChangeMap O O' K' B.centralizer.Z Z ∈
        minimalCongruentLie L (BuildingData.centralizerTorus (F := L) R.buildingData hC) hC n)
    (hTsq : MoyPrasadHom.Commutes (rationalExtend K K' B.centralizer.Z)
      (GenericLie.baseChangeMap O O' K' B.centralizer.Z)
      (moyPrasadWeaklyInducedTorusHom F (B.centralizerTorus hT) hT hr hrs hs hWeak)
      (moyPrasadWeaklyInducedTorusHom L (BuildingData.centralizerTorus (F := L) R.buildingData hC)
        hC hn hnm hm hWeak')) :
    MoyPrasadHom.Commutes (rationalExtend K K' H) (GenericLie.baseChangeMap O O' K' H) φ ψ :=
  productHom_commutes_of_factors B hT x R.buildingData hC y hφ hψ
    (rationalExtend K K' H) (GenericLie.baseChangeMap O O' K' H) hJ hLr hLs
    (rationalExtend K K' B.centralizer.Z) (GenericLie.baseChangeMap O O' K' B.centralizer.Z)
    (B.rationalExtend_centralizer_j R)
    (fun Z => GenericLie.baseChangeMap_map O O' K' B.centralizer.j Z) hPT hdT hTsq
    (B.baseChangeRoot R)
    (fun a _ _ hρ hρ' => B.baseChange_rootHom_commutes R hT x hC y a hrs hs hnm hm hF hLs hρ hρ')
    (fun a _ hg => B.rationalExtend_mem_rootBlockSubgroup R x y a hF hg)
    (fun a _ hZ => B.baseChangeMap_mem_moyPrasadRootBlockLie R hT x hC y a hLr hZ)

end BuildingData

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
private local instance ramifiedTorusSquareAffine :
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

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- For a finite extension `L/F` with ramification index `e`, the weakly induced comparisons
of the centralizer torus of `B` at depths `(r, s)` and of its base change at depths `(n, m)`
commute with scalar extension of points and tangent vectors, for an induced power
factorization whose induced torus stays induced after base change and `m ≤ e·s`. -/
theorem baseChange_torusHom_commutes (j : SeparableClosure F ≃ₐ[L] SeparableClosure L)
    (hj : algebraMap K K' = inertiaFixedFieldMap F L j) {e : ℕ} (he : IsRamificationIndex F L e)
    (he₀ : 0 < e) (hT : IsTorus B.centralizer.Z) (hC : IsTorus R.buildingData.centralizer.Z)
    {r s n m : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hn : 0 < n) (hnm : n ≤ m) (hm : m ≤ 2 * n) (hmc : m ≤ (e : ℝ≥0) * s)
    (hWeak : IsWeaklyInducedTorus F (B.centralizerTorus hT))
    (hWeak' : IsWeaklyInducedTorus L (BuildingData.centralizerTorus (F := L) R.buildingData hC))
    (D : WeaklyInducedFactorization F (B.centralizerTorus hT)) [IsAffine D.induced.X.left]
    [IsAffine ((CommGroupScheme.baseChange (algebraBaseMap K K')).obj D.induced).X.left]
    (hU' : IsInducedTorus ((CommGroupScheme.baseChange (algebraBaseMap K K')).obj D.induced)) :
    MoyPrasadHom.Commutes (rationalExtend K K' B.centralizer.Z)
      (GenericLie.baseChangeMap O O' K' B.centralizer.Z)
      (moyPrasadWeaklyInducedTorusHom F (B.centralizerTorus hT) hT hr hrs hs hWeak)
      (moyPrasadWeaklyInducedTorusHom L (BuildingData.centralizerTorus (F := L) R.buildingData hC)
        hC hn hnm hm hWeak') := by
  have : IsAffine ((CommGroupScheme.baseChange (algebraBaseMap K K')).obj
      (B.centralizerTorus hT)).X.left :=
    (inferInstance : IsAffine (BuildingData.centralizerTorus (F := L) R.buildingData hC).X.left)
  exact moyPrasadWeaklyInducedTorusHom_commutes_torusExtend F L j hj he he₀
    (B.centralizerTorus hT) hT hWeak hC hWeak' D hU' hr hrs hs hn hnm hm hmc

end BuildingData

end Langlands.Geometry.Building.MaximalUnramified

namespace Langlands.Geometry.Building

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangeStatementAffine {k K : Type u} [Field k] [Field K]
    [Algebra k K] {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] :
    IsAffineHom (baseChanged k K H).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd H.X.hom (algebraBaseMap k K))
  infer_instance

/-- For building data `B` over a field `k` with a discrete valuation and building data `R` over
an extension field `K` with a discrete valuation on the literal base change of the torus
inclusion of `B`, the pullback of every indivisible relative root of `B` is an indivisible
relative root of `R`. Scalar extension of tangent vectors carries the root vector coordinate of
a point of the root group of a nonzero root `a` without higher multiples to the root vector
coordinate of the scalar extension of the point for the pullback of `a`. It carries every block
vector coordinate of such a point, for a nonzero `a` such that `2a` has no higher multiples, to
every block vector coordinate of the scalar extension for the pullback of `a`. -/
def BaseChangeRootCoordinatesStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K]
    (v : Valuation k (WithZero (Multiplicative ℤ)))
    (w : Valuation K (WithZero (Multiplicative ℤ)))
    (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]
    (B : IntegerValuationBuildingData v H) (R : B.BaseChange w),
    (∀ a ∈ RelativeRoot.indivisibleRoots B.i,
      characterLattice.baseChange (algebraBaseMap k K) B.S a ∈
        RelativeRoot.indivisibleRoots R.buildingData.i) ∧
    (∀ (R₀ R₀' : Type u) [CommRing R₀] [Algebra R₀ k] [CommRing R₀'] [Algebra R₀' K]
      [Smooth H.X.hom] [Smooth (baseChanged k K H).X.hom]
      {a : characterLattice B.S} (ha : a ≠ 0) (hhigh : HasNoHigherRoots B.i a)
      {a' : characterLattice R.buildingData.S} (ha' : a' ≠ 0)
      (hhigh' : HasNoHigherRoots R.buildingData.i a'),
      a' = characterLattice.baseChange (algebraBaseMap k K) B.S a →
      ∀ g ∈ rootGroupPoints B.i a,
        GenericLie.baseChangeMap R₀ R₀' K H
            (rootVectorLie B.i B.isMaximalSplitTorus.1.1 ha hhigh R₀ g) =
          rootVectorLie R.buildingData.i R.buildingData.isMaximalSplitTorus.1.1 ha' hhigh' R₀'
            (rationalExtend k K H g)) ∧
    (∀ (R₀ R₀' : Type u) [CommRing R₀] [Algebra R₀ k] [CommRing R₀'] [Algebra R₀' K]
      [Smooth H.X.hom] {a : characterLattice B.S}, a ≠ 0 → HasNoHigherRoots B.i (2 • a) →
      ∀ {θ : rationalPoints H → GenericLie R₀ H}
        {θ' : rationalPoints (baseChanged k K H) → GenericLie R₀' (baseChanged k K H)},
      IsBlockVectorLie B.i a R₀ θ →
      IsBlockVectorLie R.buildingData.i
        (characterLattice.baseChange (algebraBaseMap k K) B.S a) R₀' θ' →
      ∀ g ∈ rootGroupPoints B.i a,
        GenericLie.baseChangeMap R₀ R₀' K H (θ g) = θ' (rationalExtend k K H g))

/-- Proof of `BaseChangeRootCoordinatesStatement` from
`IntegerValuationBuildingData.BaseChange.baseChange_mem_indivisibleRoots`,
`IntegerValuationBuildingData.BaseChange.rootVectorLie_eq` and
`IntegerValuationBuildingData.BaseChange.blockVectorLie_eq`. -/
theorem baseChangeRootCoordinates : BaseChangeRootCoordinatesStatement.{u} := by
  intro k K _ _ _ v w H _ B R
  refine ⟨fun a ha => R.baseChange_mem_indivisibleRoots ha, ?_, ?_⟩
  · intro R₀ R₀' _ _ _ _ _ _ a ha hhigh a' ha' hhigh' h g hg
    exact R.rootVectorLie_eq R₀ R₀' ha hhigh ha' hhigh' h hg
  · intro R₀ R₀' _ _ _ _ _ a ha h2 θ θ' hθ hθ' g hg
    exact R.blockVectorLie_eq R₀ R₀' ha h2 hθ hθ' hg

end Langlands.Geometry.Building
