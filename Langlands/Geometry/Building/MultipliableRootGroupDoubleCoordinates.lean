import Langlands.Geometry.Building.MultipliableRootGroupCoordinatesExistenceProof

/-! # Valued unitary coordinates of a multipliable root group that see the doubled root

For a multipliable relative root `b` over the maximal unramified field, the Library's valued
unitary coordinates `R_{E/K} U_{L/E} → U_b ⊆ G` can be chosen so that the coordinate point of
`(u, v)` lies in the doubled root group `U_{2b}` exactly when `u = 0`. The record
`ValuedUnitaryRootGroupCoordinates` does not keep this property; this module proves it for the
coordinates produced by the Library's existence proof.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

section

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
  {B : MaximalUnramified.BuildingData F G} {b : characterLattice B.S}

/-- Valued unitary coordinates `P` of `U_b` *see the doubled root* if the coordinate point of
`p = (u, v)` lies in the doubled root group `U_{2b}(K)` exactly when `u = 0`. -/
def ValuedUnitaryRootGroupCoordinates.IsDoubleRootCentral
    (P : ValuedUnitaryRootGroupCoordinates B b) : Prop :=
  ∀ p : SU3Root.rationalParameters P.base P.extension,
    rationalPoints.map P.inclusion
        ((AffineWeil.sectionsEquiv (inertiaFixedField F) P.base
          (SU3Root.unitaryParameterGroup P.base P.extension)).symm
          ((SU3Root.unitaryRationalPointsEquiv P.base P.extension).symm p)) ∈
      rootGroupPoints B.i (2 • b) ↔ p.first = 0

end

set_option maxHeartbeats 400000 in
open Langlands.GroupScheme.RelativeRoot in
/-- **Valued unitary coordinates whose central coordinates give the doubled root group.** For
a nonarchimedean local field `F`, an affine group scheme `G` over the maximal unramified field
`K` with building data `B`, and a relative root `b` with `2 • b` a relative root, there are
valued scheme-level unitary coordinates `R_{E/K} U_{L/E} → G` of the root group `U_b` such
that the coordinate point of `p = (u, v)` lies in `U_{2b}(K)` if and only if `u = 0`. -/
theorem exists_valuedUnitaryRootGroupCoordinates_double {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
    (B : MaximalUnramified.BuildingData F G) (b : relativeRoots B.i)
    (h2b : 2 • (b : characterLattice B.S) ∈ relativeRoots B.i) :
    ∃ P : ValuedUnitaryRootGroupCoordinates B b, P.IsDoubleRootCentral := by
  have hG := B.isConnectedReductive
  have hi := B.isMaximalSplitTorus
  have hS : IsSplitTorus B.S.toGrp := hi.1.1
  let : Smooth G.X.hom := hG.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffineHom B.S.toGrp.X.hom := hS.isAffineHom
  let : IsAffine B.S.toGrp.X.left := isAffine_of_isAffineHom B.S.toGrp.X.hom
  let Z := B.centralizer
  let : IsClosedImmersion Z.j.hom.hom.left := Z.isClosedSubgroup
  let : IsAffine Z.Z.X.left := isAffine_of_isAffineHom Z.j.hom.hom.left
  let : Mono Z.j.hom.hom := Z.isRepresentedBy.1
  have hq := MaximalUnramified.isQuasiSplit F hG
  have hZ : IsTorus Z.Z := isTorus_of_quasiSplit_torusCentralizer
    quasiSplitTorusCentralizerExistence maximalSplitTorusConjugacy hq hi Z.isRepresentedBy
  have hF : HasOppositeFactorPairs B.i := by
    intro a ha g hg hg1
    exact ((rootRankOneFactorization _ G hG B.S B.i hi) a ha g hg hg1).1.exists
  have hb := mem_indivisibleRoots_of_double_mem hS hF b h2b
  obtain ⟨C, hn⟩ := algebraicSU3RootCoordinatesExistence.{u} _ G hG B.S (Z.asTorus hZ) B.i
    Z.j Z.s hi hZ Z.isRepresentedBy Z.comp_eq b hb h2b
  -- The root group, its doubled root group and a Heisenberg normal form.
  have hb0 : (b : characterLattice B.S) ≠ 0 := (mem_relativeRoots.mp b.property).1
  have h2b0 : 2 • (b : characterLattice B.S) ≠ 0 := hS.nsmul_ne_zero hb0 (by omega)
  have hhigh : ∀ n : ℕ, 3 ≤ n → n • (b : characterLattice B.S) ∉ relativeRoots B.i :=
    fun _ hn => (relativeRootSystem _ G hG B.S B.i hi).nsmul_not_mem_of_three_le b.property hn
  obtain ⟨U, jU, hjU, hjUc, -, -⟩ :=
    subgroup_has_smooth_closed_representative hS B.i (b : characterLattice B.S) hb0
  obtain ⟨U₂, j₂, hj₂, -, -, -⟩ :=
    subgroup_has_smooth_closed_representative hS B.i (2 • (b : characterLattice B.S)) h2b0
  let : IsAffineHom U.X.hom := hjUc.isAffineHom
  let : Mono jU.hom.hom := hjU.1
  obtain ⟨D⟩ := nonempty_doubleRootCommutatorPairing hS B.i hb0 hhigh hjU hj₂
  obtain ⟨d, e, he⟩ := D.weightVectorStructure.1
  let : IsAffineHom D.V.X.hom := IsVectorGroupOfDimension.isAffineHom ⟨e, he.1⟩
  obtain ⟨m, e', he'⟩ := weightVectorCoordinatesOfNoHigherRoots hS B.i h2b0
    (hasNoHigherRoots_two_nsmul hhigh) hj₂
  let : IsAffineHom U₂.X.hom := IsVectorGroupOfDimension.isAffineHom ⟨e', he'.1⟩
  let N := heisenbergNormalForm D hS hb0 hhigh
  -- The positive coordinates as rational points of the representative `U`.
  let φe : SU3Root.rationalParameters C.base C.extension ≃* rationalPoints U :=
    C.positive.equiv.trans (hjU.pointsEquiv (Over.mk (𝟙 _))).symm
  have hφj : ∀ p, φe p ≫ jU.hom.hom = (C.positive.equiv p : rationalPoints G) := fun p =>
    hjU.pointsEquiv_symm_comp _
  -- The coordinate point of `p` lies in the doubled root group iff `p` is central.
  have hdouble : ∀ p, (C.positive.equiv p : rationalPoints G) ∈
      rootGroupPoints B.i (2 • (b : characterLattice B.S)) ↔ p.first = 0 := by
    intro p
    rw [C.positive.double]
    constructor
    · rintro ⟨p', hp', hpp'⟩
      have hpp : p' = p := C.positive.equiv.injective (Subtype.ext hpp')
      rw [← hpp]
      exact hp'
    · intro hp
      exact ⟨p, hp, rfl⟩
  have hcentral : ∀ p, φe p ≫ D.q.hom.hom = 1 ↔ p.first = 0 := by
    intro p
    rw [← mem_range_kernelι_iff D.q, D.isFppfQuotient.2.2.2]
    change φe p ≫ jU.hom.hom ∈ rootGroupPoints B.i (2 • (b : characterLattice B.S)) ↔ _
    rw [hφj]
    exact hdouble p
  have hscale := fun c hc0 => C.exists_act_eq_scale hi Z.comp_eq jU hjU φe hφj c hc0
  obtain ⟨A, Bl, H, hA, hB, hform⟩ := N.exists_unitaryChartForm e e' hS hb0 hhigh he he'
    φe.toMonoidHom φe.injective φe.surjective hcentral hscale
  let : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  let : Infinite (inertiaFixedField F) :=
    Infinite.of_injective _ (algebraMap F (inertiaFixedField F)).injective
  obtain ⟨ψ, hψ, hrep⟩ := Langlands.GroupScheme.RelativeRoot.unitaryChartUpgrade.{u}
    (inertiaFixedField F) B.S G U U₂ B.i (b : characterLattice B.S)
    jU hjU j₂ hj₂ D N hS hb0 hhigh e e' he he' C.base C.extension A Bl H φe.toMonoidHom
    hA hB hform
  -- The depths at the Weyl-normalized origin.
  have hH := MaximalUnramified.valuationSubring_isHenselian F
  have hdepth := (C.coordinateOrigin_depths Z hZ B.apartment B.isOmegaCompatible hG hi
    b.property hn
    (IntegerValuation.isNormCalibrated_henselianSeparableAddValuation hH C.extension)
    (SU3Root.henselianSeparableAddValuation_quadratic_bar _ C.base C.extension
      (MaximalUnramified.valuation F) hH)).1
  have hmap : ∀ y, rationalPoints.map (ψ ≫ jU) y = rationalPoints.map ψ y ≫ jU.hom.hom := by
    intro y
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hfinal : ∀ p : SU3Root.rationalParameters C.base C.extension,
      rationalPoints.map (ψ ≫ jU)
          ((AffineWeil.sectionsEquiv (inertiaFixedField F) C.base
            (SU3Root.unitaryParameterGroup C.base C.extension)).symm
            ((SU3Root.unitaryRationalPointsEquiv C.base C.extension).symm p)) ∈
        rootGroupPoints B.i (2 • (b : characterLattice B.S)) ↔ p.first = 0 := by
    intro p
    rw [hmap, hψ, MulEquiv.coe_toMonoidHom, hφj]
    exact hdouble p
  refine ⟨⟨C.base, C.extension, ψ ≫ jU, hrep, C.coordinateOrigin Z hZ B.apartment hn,
    fun p => ?_⟩, hfinal⟩
  rw [hmap, hψ, MulEquiv.coe_toMonoidHom, hφj]
  exact hdepth p

end Langlands.Geometry.Building
