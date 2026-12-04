import Langlands.BruhatTits.IntegralModels.ConcaveFactorModels
import Langlands.BruhatTits.IntegralModels.OrderedFixerFactorizationProof
import Langlands.Geometry.Building.KPConcaveCellFactorization
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedCongruenceProof

/-! # The ordered open cell and the congruence subgroups of a model of `G(K)_{x,g}`

Let `g` be a real function, concave on `Φ ∪ {0}` and nonnegative on the relative roots. Assume
the cell factorization at `g` (`CellFactorizationAt`): an element of `G(K)_{x,g}` that is an
ordered product of depth-zero factors has its factors at depth `g`. Then for every smooth model `M`
with integral points `G(K)_{x,g}` and smooth factor models at depth `g` mapping to `M`, the
ordered multiplication of the factor models is an open immersion into `M`: it is the pullback
of the open cell of the depth-zero model. Consequently the `n`-th congruence subgroup of `M`
lies in `G(K)_{x,g+n}`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.BruhatTits.IntegralModels

/-- A function concave on `Φ ∪ {0}` in the sense of `IsDepthConcave` is nonnegative at
zero: concavity at `0 = 0 + 0` gives `g(0) ≤ 2 g(0)`. -/
theorem zero_le_of_isDepthConcave_ord {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {i : S.toGrp ⟶ G} {g : characterLattice S → ℝ}
    (hconc : KPApartmentData.IsDepthConcave (i := i) (fun b => DepthIndex.ord (g b))) :
    0 ≤ g 0 := by
  have h := hconc 0 (Or.inr rfl) 0 (Or.inr rfl) (by rw [add_zero]; exact Or.inr rfl)
  rw [add_zero, DepthIndex.ord_add_ord, DepthIndex.ord_le_ord] at h
  linarith

/-- A function concave on `Φ ∪ {0}` satisfies `g(2a) ≤ 2 g(a)` when `a` and `2a` are roots. -/
theorem two_smul_le_of_isDepthConcave_ord {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {i : S.toGrp ⟶ G} {g : characterLattice S → ℝ}
    (hconc : KPApartmentData.IsDepthConcave (i := i) (fun b => DepthIndex.ord (g b)))
    {a : characterLattice S} (ha : a ∈ relativeRoots i) (h2 : 2 • a ∈ relativeRoots i) :
    g (2 • a) ≤ 2 * g a := by
  have h := hconc a (Or.inl ha) a (Or.inl ha) (by rw [← two_nsmul]; exact Or.inl h2)
  rw [← two_nsmul, DepthIndex.ord_add_ord, DepthIndex.ord_le_ord] at h
  linarith

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

/-- The point form of the open-cell factorization at one real depth function `g`: an element
of `G(K)_{x,g}` that is an ordered product of depth-zero factors for a generic cocharacter has
its factors at depth `g`. `DepthMoyPrasadCellFactorizationStatement` asserts this for every
`g` concave on `Φ ∪ {0}` and nonnegative on the relative roots. -/
def CellFactorizationAt (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (g : characterLattice B.S → ℝ) : Prop :=
  ∀ (ν : cocharacterLattice B.S), IsGenericCocharacter B.i ν →
    ∀ (nneg npos : ℕ) (aneg : Fin nneg → relativeRoots B.i)
      (apos : Fin npos → relativeRoots B.i),
      Function.Injective aneg →
      Set.range (fun j => (aneg j : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i (-ν) →
      Function.Injective apos →
      Set.range (fun j => (apos j : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i ν →
    ∀ (u : Fin nneg → rationalPoints H) (t : rationalPoints H)
      (v : Fin npos → rationalPoints H),
      (∀ j, u j ∈ B.apartment.filtration x (aneg j) 0) →
      t ∈ (B.depthTorusFiltration hT (DepthIndex.ord 0)).map
        (rationalPoints.map B.centralizer.j) →
      (∀ k, v k ∈ B.apartment.filtration x (apos k) 0) →
      (List.ofFn u).prod * t * (List.ofFn v).prod ∈
        B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) →
      (∀ j, u j ∈ B.apartment.filtrationBlock x g (aneg j)) ∧
        t ∈ (B.depthTorusFiltration hT (DepthIndex.ord (g 0))).map
          (rationalPoints.map B.centralizer.j) ∧
        ∀ k, v k ∈ B.apartment.filtrationBlock x g (apos k)

/-- `DepthMoyPrasadCellFactorizationStatement` gives the cell factorization at every concave
function nonnegative on the relative roots. -/
theorem cellFactorizationAt_of_statement (hcf : DepthMoyPrasadCellFactorizationStatement.{u})
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (g : characterLattice B.S → ℝ)
    (hconc : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (g b)))
    (hnn : ∀ a ∈ relativeRoots B.i, 0 ≤ g a) : CellFactorizationAt B hT x g :=
  hcf F H B hT x g hconc hnn

section Family

variable {B : MaximalUnramified.BuildingData F H} (hT : IsTorus B.centralizer.Z)
  {E : UnramifiedZeroDatum F H} (hrep : (torusCentralizer B.i).IsRepresentedBy E.i)
  {x : B.Apartment} {N₀ : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H}
  (A : TorusRootModelFamilyData B E x {x} N₀)

include hrep in
open OrderedFixerFactorizationProof in
set_option maxHeartbeats 3200000 in
/-- **The ordered open cell at real concave depths.** Let the family `A` over the point `x`
have an open ordered multiplication for injective enumerations `aneg`, `apos` of the
indivisible roots positive on `-ν` and on `ν`, for a generic cocharacter `ν`. Let `g` be
concave on `Φ ∪ {0}` and nonnegative on the relative roots, `M` a smooth model of `H` with
integral points `G(K)_{x,g}`, and `N j` smooth factor models whose integral points map onto
the factor sets at depth `g`. Given the cell factorization at `g`, the ordered
multiplication of any model homomorphisms `φ j : N j → M` over the factor inclusions is an
open immersion into `M`. -/
theorem TorusRootModelFamilyData.isOpenImmersion_concaveCell
    (hN₀pts : N₀.integralPoints = B.minimalCongruentMoyPrasad hT x 0)
    (ν : cocharacterLattice B.S) (hν : IsGenericCocharacter B.i ν)
    {nneg npos : ℕ} (aneg : Fin nneg → relativeRoots B.i)
    (apos : Fin npos → relativeRoots B.i) (hanegi : Function.Injective aneg)
    (haneg : Set.range (fun j => (aneg j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i (-ν))
    (haposi : Function.Injective apos)
    (hapos : Set.range (fun j => (apos j : characterLattice B.S)) =
      RelativeRoot.indivisiblePositiveRoots B.i ν)
    (hcell : IsOpenImmersion (A.orderedIntegralMultiplication aneg apos).left)
    (g : characterLattice B.S → ℝ)
    (hconc : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (g b)))
    (hnn : ∀ a ∈ relativeRoots B.i, 0 ≤ g a)
    (hcf : CellFactorizationAt B hT x g)
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H) (hM : M.IsSmooth)
    (hpts : M.integralPoints = B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)))
    (N : ∀ j, IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
        (A.genericGroup (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j)))
    (hNs : ∀ j, (N j).IsSmooth)
    (hNpts : ∀ j, (((N j).integralPoints.map (rationalPoints.map
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))) :
        Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
      B.concaveFactorSet hT x g (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))
    (φ : ∀ j, (N j).Hom M
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))) :
    IsOpenImmersion (RelativeRoot.orderedMultiplication fun j => (φ j).hom).left := by
  classical
  obtain ⟨hdvr, hhens, hsep⟩ := fixedFieldIntegers_strictHenselian F
  let := hdvr
  let := hhens
  let := hsep
  let idx := TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos
  have hidxNeg (j : Fin nneg) : idx (Fin.castAdd (npos + 1) j) = some (aneg j) :=
    orderedIntegralIndex_castAdd aneg apos j
  have hidxTorus : idx (Fin.natAdd nneg 0) = none :=
    orderedIntegralIndex_natAdd_zero aneg apos
  have hidxPos (j : Fin npos) : idx (Fin.natAdd nneg j.succ) = some (apos j) :=
    orderedIntegralIndex_natAdd_succ aneg apos j
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  have hid : ∀ {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
      (z : rationalPoints G), rationalPoints.map (𝟙 G) z = z := by
    intro G z
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  have h0 : 0 ≤ g 0 := zero_le_of_isDepthConcave_ord hconc
  have hnn' : ∀ b ∈ relativeRoots B.i ∪ {0}, (fun _ => (0 : ℝ)) b ≤ g b := by
    rintro b (hb | hb)
    · exact hnn b hb
    · rw [Set.mem_singleton_iff] at hb
      rw [hb]
      exact h0
  have hzero : ∀ o, B.concaveFactorSet hT x g o ⊆ B.minimalCongruentFactorSet hT x 0 o := by
    intro o
    rw [← B.concaveFactorSet_eq_zero hT x (g := fun _ => (0 : ℝ)) (fun _ _ => rfl) o]
    exact B.concaveFactorSet_antitone hT x hnn' o
  have hmemN : ∀ j, ∀ z ∈ (N j).integralPoints,
      rationalPoints.map (A.genericMap (idx j)) z ∈ B.concaveFactorSet hT x g (idx j) := by
    intro j z hz
    rw [← hNpts j]
    exact ⟨z, hz, rfl⟩
  have hτ : ∀ j, Nonempty ((N j).Hom (A.model (idx j)) (𝟙 _)) := fun j =>
    hext _ _ (𝟙 _) (N j) (A.model (idx j)) (hNs j) fun z hz => by
      have h1 := hzero (idx j) (hmemN j z hz)
      rw [← A.integralPoints_map_eq_factorSet_zero hT hrep (idx j)] at h1
      obtain ⟨z', hz', hzz'⟩ := h1
      rw [hid, ← A.genericMap_injective hrep (idx j) hzz']
      exact hz'
  let τ := fun j => (hτ j).some
  have hπ : Nonempty (M.Hom N₀ (𝟙 H)) := hext _ _ (𝟙 H) M N₀ hM fun z hz => by
    rw [hpts] at hz
    rw [hid, hN₀pts, ← B.depthMoyPrasad_eq_zero hT x (g := fun _ => (0 : ℝ)) (fun _ _ => rfl)]
    exact B.depthMoyPrasad_antitone hT x le_rfl hnn' hz
  let π := hπ.some
  refine IntegralModel.isOpenImmersion_orderedMultiplication_of_cellPullback π
    (fun j => A.genericMap (idx j)) N (fun j => A.model (idx j)) φ
    (fun j => A.modelMap (idx j)) τ hcell hM ?_
  intro m y hmy
  let p (j : Fin (nneg + (npos + 1))) := rationalPoints.map (A.genericMap (idx j))
    ((A.model (idx j)).integralPointMap (y j))
  have hπm : N₀.integralPointMap (m ≫ π.hom.hom.hom) = M.integralPointMap m := by
    have h := π.integralPointMap_naturality m
    change N₀.integralPointMap (m ≫ π.hom.hom.hom) = _ at h
    simpa [rationalPoints.map] using h
  have hmprod : M.integralPointMap m = (List.ofFn p).prod := by
    rw [← hπm, hmy, IntegralModel.integralPointMap_orderedPoints]
  have hprod : (List.ofFn p).prod ∈ B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) := by
    rw [← hmprod, ← hpts]
    exact ⟨m, rfl⟩
  have hp0 : ∀ j, p j ∈ B.minimalCongruentFactorSet hT x 0 (idx j) := by
    intro j
    rw [← A.integralPoints_map_eq_factorSet_zero hT hrep (idx j)]
    exact ⟨_, ⟨y j, rfl⟩, rfl⟩
  have hu0 : ∀ j, p (Fin.castAdd (npos + 1) j) ∈ B.apartment.filtration x (aneg j) 0 := by
    intro j
    have h := hp0 (Fin.castAdd (npos + 1) j)
    rw [hidxNeg, minimalCongruentFactorSet_zero_some B hT x] at h
    exact h
  have hv0 : ∀ j, p (Fin.natAdd nneg j.succ) ∈ B.apartment.filtration x (apos j) 0 := by
    intro j
    have h := hp0 (Fin.natAdd nneg j.succ)
    rw [hidxPos, minimalCongruentFactorSet_zero_some B hT x] at h
    exact h
  have ht0 : p (Fin.natAdd nneg 0) ∈ (B.depthTorusFiltration hT (DepthIndex.ord 0)).map
      (rationalPoints.map B.centralizer.j) := by
    have h := hp0 (Fin.natAdd nneg 0)
    rw [hidxTorus] at h
    rw [B.depthTorusFiltration_ord_of_nonneg hT le_rfl, Real.toNNReal_zero]
    exact h
  rw [list_prod_ofFn_eq] at hprod
  obtain ⟨hu, ht, hv⟩ := hcf ν hν nneg npos aneg apos hanegi haneg
    haposi hapos _ _ _ hu0 ht0 hv0 hprod
  rw [B.depthTorusFiltration_ord_of_nonneg hT h0] at ht
  have hg : ∀ j, p j ∈ B.concaveFactorSet hT x g (idx j) := by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [hidxNeg]
      exact hu j
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [hidxTorus]
        exact ht
      · rw [hidxPos]
        exact hv j
  intro j
  have h1 := hg j
  rw [← hNpts j] at h1
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := h1
  refine ⟨w, (A.model (idx j)).integralPointMap_injective ?_⟩
  have h := (τ j).integralPointMap_naturality w
  change (A.model (idx j)).integralPointMap (w ≫ (τ j).hom.hom.hom) = _ at h
  rw [h]
  apply A.genericMap_injective hrep (idx j)
  rw [hid, hw]

end Family

variable (F) in
set_option maxHeartbeats 3200000 in
/-- **Congruence subgroups of a model at real concave depths.** Given the cell factorization
at `g`, for `g` concave on `Φ ∪ {0}` and nonnegative on
the relative roots and a smooth model `M` of `H` with integral points `G(K)_{x,g}`, the `n`-th
congruence subgroup of `M` lies in `G(K)_{x,g+n}`. -/
theorem congruenceSubgroupAt_le_depthMoyPrasad
    (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)
    (g : characterLattice B.S → ℝ)
    (hconc : KPApartmentData.IsDepthConcave (i := B.i) (fun b => DepthIndex.ord (g b)))
    (hnn : ∀ a ∈ relativeRoots B.i, 0 ≤ g a)
    (hcf : CellFactorizationAt B hT x g)
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H) (hM : M.IsSmooth)
    (hpts : M.integralPoints = B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)))
    (n : ℕ+) :
    M.congruenceSubgroupAt n ≤
      B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b + ((n : ℕ) : ℝ))) := by
  have h0 : 0 ≤ g 0 := zero_le_of_isDepthConcave_ord hconc
  have h2 : ∀ a : relativeRoots B.i, 2 • (a : characterLattice B.S) ∈ relativeRoots B.i →
      g (2 • (a : characterLattice B.S)) ≤ 2 * g a := fun a h2a =>
    two_smul_le_of_isDepthConcave_ord hconc a.2 h2a
  obtain ⟨E, hrep, N₀, -, hN₀pts, A, hA⟩ := exists_minimalCongruentDepthZeroCell B hT x
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := B.isMaximalSplitTorus.1.1.exists_genericCocharacter B.i
  obtain ⟨nneg, aneg, hanegi, haneg⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration (-ν)
  obtain ⟨npos, apos, haposi, hapos⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration ν
  have hcell := hA ν hν nneg npos aneg apos hanegi haneg haposi hapos
  let idx := TorusRootModelFamilyData.orderedIntegralIndex (C := B) aneg apos
  have hext := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
  choose N hNs hNc hNpts hNcong using
    fun j => A.exists_concaveFactorModel hT hrep (idx j) g h0 h2
  have hφ : ∀ j, Nonempty ((N j).Hom M (A.genericMap (idx j))) := fun j =>
    hext _ _ (A.genericMap (idx j)) (N j) M (hNs j) fun z hz => by
      rw [hpts]
      apply B.concaveFactorSet_subset hT x g h0 (idx j)
      rw [← hNpts j]
      exact ⟨z, hz, rfl⟩
  let φ := fun j => (hφ j).some
  have hopen := A.isOpenImmersion_concaveCell hT hrep hN₀pts ν hν aneg apos hanegi haneg
    haposi hapos hcell g hconc hnn hcf M hM hpts N hNs hNpts φ
  intro z hz
  obtain ⟨w, hw, rfl⟩ := IntegralModel.exists_congruenceFactors_of_isOpenImmersion φ hopen n hz
  refine (B.depthMoyPrasad hT x _).list_prod_mem fun h hh => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hh
  have hmem : rationalPoints.map (A.genericMap (idx j)) ((N j).integralPointMap (w j)) ∈
      B.concaveFactorSet hT x (fun b => g b + ((n : ℕ) : ℝ)) (idx j) := by
    rw [← hNcong j n]
    exact ⟨_, ⟨w j, hw j, rfl⟩, rfl⟩
  have h0n : 0 ≤ g 0 + ((n : ℕ) : ℝ) := add_nonneg h0 (Nat.cast_nonneg _)
  exact B.concaveFactorSet_subset hT x (fun b => g b + ((n : ℕ) : ℝ)) h0n _ hmem

end Langlands.BruhatTits.IntegralModels
