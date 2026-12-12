import Langlands.Global.ArchimedeanIwasawaChart
import Langlands.Automorphic.GeneralLinearAdelicForms
import Langlands.Representation.RealReductive.Instances.GeneralLinear
import Langlands.Shimura.Unitary.RealPositivity

/-! # The real reductive group of archimedean adelic matrices

The local matrix models of Wallach, *Real Reductive Groups I*, Examples 2.1.2
(1) and (3), combine in the real algebra of matrices over the mixed space.
The Cartan fixed subgroup of §2.1.5 agrees with the standard infinite compact
on both matrices and scheme points.
-/

set_option autoImplicit false

noncomputable section

universe u
open scoped Classical
open NumberField Langlands.Shimura Langlands.RealReductive

namespace Langlands.Global

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)
local notation "RP" => {v : InfinitePlace K // InfinitePlace.IsReal v}
local notation "CP" => {v : InfinitePlace K // InfinitePlace.IsComplex v}
local notation "RM" => Matrix (Fin r) (Fin r) ℝ
local notation "CM" => Matrix (Fin r) (Fin r) ℂ
local notation "AM" => ArchimedeanMatrix K r
local notation "PM" => ((RP → RM) × (CP → CM))

/-- The given matrix topology agrees with the real module topology. -/
instance instIsModuleTopologyArchimedeanMatrix : IsModuleTopology ℝ AM :=
  isModuleTopologyOfFiniteDimensional

private theorem positiveRealPlaces (I : Type*) [Fintype I] :
    (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (I → RM)).IsPositive := by
  intro x hx
  change 0 < LinearMap.trace ℝ _ (LinearMap.mulLeft ℝ (star x * x))
  rw [trace_mulLeft_pi]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i,
    isPositive_ofStar_realMatrix r (x i) hi⟩
  by_cases hj : x j = 0
  · simp [Pi.mul_apply, Pi.star_apply, hj]
  · exact (isPositive_ofStar_realMatrix r (x j) hj).le

private theorem positivePlaceMatrices :
    (AlgebraInvolution.ofStar : AlgebraInvolution ℝ PM).IsPositive := by
  rintro ⟨a, b⟩ hx
  change 0 < LinearMap.trace ℝ PM
    ((LinearMap.mulLeft ℝ (star a * a)).prodMap (LinearMap.mulLeft ℝ (star b * b)))
  rw [LinearMap.trace_prodMap']
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hx (Prod.ext ha hb)
    rw [ha, mul_zero, LinearMap.mulLeft_zero_eq_zero, map_zero, zero_add]
    exact piConjTranspose_isPositive r CP b hb
  · have h := positiveRealPlaces r RP a ha
    by_cases hb : b = 0
    · rw [hb, mul_zero, LinearMap.mulLeft_zero_eq_zero, map_zero, add_zero]
      exact h
    · exact add_pos h (piConjTranspose_isPositive r CP b hb)

open ArchimedeanGL in
/-- The matrix star on mixed archimedean coordinates is positive for the real regular trace. -/
theorem isPositive_ofStar_archimedeanMatrix :
    (AlgebraInvolution.ofStar : AlgebraInvolution ℝ AM).IsPositive := by
  let e : PM ≃ₐ[ℝ] AM := AlgEquiv.ofLinearEquiv
    (matrixPlaceCoordinates K r).symm.toLinearEquiv (assembleMatrix_one K r)
    (fun x y => (assembleMatrix_mul K r x.1 y.1 x.2 y.2).symm)
  exact (AlgebraInvolution.isPositive_iff_of_algEquiv AlgebraInvolution.ofStar
    AlgebraInvolution.ofStar e (fun _ => rfl)).mp (positivePlaceMatrices K r)

private def ofCoordinates {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (e : G ≃ₜ* ArchimedeanGL K r) : RealReductiveGroup AM G where
  dagger := AlgebraInvolution.ofStar
  dagger_isPositive := isPositive_ofStar_archimedeanMatrix K r
  toUnits := e.toMonoidHom
  isEmbedding := e.toHomeomorph.isEmbedding
  equations := ∅
  equations_le := Set.empty_subset _
  hull := ⊤
  mem_hull u := ⟨fun _ _ hp => absurd hp (Set.notMem_empty _), fun _ => Subgroup.mem_top u⟩
  dagger_mem_hull _ _ := Subgroup.mem_top _
  range_le := le_top
  isOpen_range := by
    convert isOpen_univ
    exact Set.eq_univ_of_forall fun u => Subgroup.mem_subgroupOf.mpr (e.surjective u.1)
  dagger_mem_range _ := e.surjective _

/-- The real reductive group of invertible matrices over the infinite adeles. -/
def infiniteAdelicGLRealReductive : RealReductiveGroup AM (InfiniteAdelicGL K r) :=
  ofCoordinates K r (archimedeanGLCoordinates K r)

namespace infiniteAdelicGLRealReductive

theorem toUnits_eq : (infiniteAdelicGLRealReductive K r).toUnits =
    (archimedeanGLCoordinates K r).toMonoidHom := rfl

theorem dagger_eq : (infiniteAdelicGLRealReductive K r).dagger =
    AlgebraInvolution.ofStar := rfl

open ArchimedeanGL in
theorem dagger_real (x : AM) (v : RP) :
    (realPlaceScalarProjection K v).mapMatrix ((infiniteAdelicGLRealReductive K r).dagger x) =
      ((realPlaceScalarProjection K v).mapMatrix x).transpose :=
  Matrix.conjTranspose_eq_transpose_of_trivial ((realPlaceScalarProjection K v).mapMatrix x)

open ArchimedeanGL in
theorem dagger_complex (x : AM) (v : CP) :
    (complexPlaceScalarProjection K v).mapMatrix ((infiniteAdelicGLRealReductive K r).dagger x) =
      ((complexPlaceScalarProjection K v).mapMatrix x).conjTranspose := rfl

/-- The Cartan involution is inverse conjugate transpose in mixed coordinates. -/
theorem cartan_val (g : InfiniteAdelicGL K r) :
    (archimedeanGLCoordinates K r ((infiniteAdelicGLRealReductive K r).cartan g)).val =
      (archimedeanGLCoordinates K r (g⁻¹)).val.conjTranspose := by
  rw [map_inv]
  exact congrArg Units.val ((infiniteAdelicGLRealReductive K r).toUnits_cartan g)

/-- The Cartan fixed subgroup consists of the orthogonal and unitary place matrices. -/
theorem maximalCompact_eq : (infiniteAdelicGLRealReductive K r).maximalCompact =
    standardInfiniteCompact K r := by
  ext g
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self,
    ArchimedeanGL.mem_standardInfiniteCompact_iff_mem_unitary,
    (archimedeanGLCoordinates K r g).isUnit.mem_unitary_iff_star_mul_self]
  rfl

end infiniteAdelicGLRealReductive

namespace GeneralLinearGroupPoints

open _root_.AlgebraicGeometry Automorphic.GroupSchemeFunctions
open scoped CategoryTheory.MonObj

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of K)

private local instance : IsAffine (GLG).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin r) (CommRingCat.of K)

/-- Transport the linear realization through the multiplicative homeomorphism
from the infinite points of the general linear group scheme. -/
def infiniteRealReductive : RealReductiveGroup AM (InfiniteAdelicGroupPoints K GLG) :=
  ofCoordinates K r ((infiniteHomeomorph K r).trans (archimedeanGLCoordinates K r))

namespace infiniteRealReductive

theorem toUnits_eq : (infiniteRealReductive K r).toUnits =
    (infiniteAdelicGLRealReductive K r).toUnits.comp (infiniteHomeomorph K r).toMonoidHom := rfl

theorem dagger_eq : (infiniteRealReductive K r).dagger =
    (infiniteAdelicGLRealReductive K r).dagger := rfl

/-- The scheme comparison intertwines the two Cartan involutions. -/
theorem infiniteHomeomorph_cartan (g : InfiniteAdelicGroupPoints K GLG) :
    infiniteHomeomorph K r ((infiniteRealReductive K r).cartan g) =
      (infiniteAdelicGLRealReductive K r).cartan (infiniteHomeomorph K r g) := by
  apply (infiniteAdelicGLRealReductive K r).toUnits_injective
  rw [RealReductiveGroup.toUnits_cartan]
  exact (infiniteRealReductive K r).toUnits_cartan g

/-- On scheme points the fixed subgroup is the comap of the standard compact. -/
theorem maximalCompact_eq : (infiniteRealReductive K r).maximalCompact =
    generalLinearStandardInfiniteCompact K r := by
  ext g
  rw [generalLinearStandardInfiniteCompact, Subgroup.mem_comap,
    ← infiniteAdelicGLRealReductive.maximalCompact_eq,
    RealReductiveGroup.mem_maximalCompact, RealReductiveGroup.mem_maximalCompact]
  change _ ↔ (infiniteAdelicGLRealReductive K r).cartan (infiniteHomeomorph K r g) =
    infiniteHomeomorph K r g
  rw [← infiniteHomeomorph_cartan, (infiniteHomeomorph K r).injective.eq_iff]

end infiniteRealReductive
end GeneralLinearGroupPoints
end Langlands.Global
