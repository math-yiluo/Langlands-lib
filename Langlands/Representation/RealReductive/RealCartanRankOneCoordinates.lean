import Langlands.Representation.RealReductive.RealCartanRankOneFixed
import Langlands.Representation.RealReductive.ThetaStableCartanRootDecomposition

/-! # Invariant form coordinates at a real Cartan wall -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)

/-- The common Cartan kernel at the two sides of a real Cayley transform. -/
def rankOneRootKernel (α : h →ₗ[ℝ] ℂ) : Submodule ℝ h :=
  LinearMap.ker (Complex.reLm.comp α)

variable (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "K" => R.fixedSubalgebra (b : G)

/-- Embed the common root kernel into the fixed Lie algebra. -/
def rankOneRootKernelInclusion : rankOneRootKernel α →ₗ[ℝ] K where
  toFun Z := ⟨(Z.1 : R.lieAlgebra),
    R.mem_fixedSubalgebra.mpr ((R.mem_cartanSubgroup.mp b.property) _ Z.1.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The positive root vector in the fixed Lie algebra. -/
def rankOneWallPositive : K :=
  ⟨P.positive, (P.mem_fixedSubalgebra_iff_rankOneCartanWall hh hα b hb _).mpr
    ⟨0, 1, 0, 0, by simp, by simp⟩⟩

/-- The negative root vector in the fixed Lie algebra. -/
def rankOneWallNegative : K :=
  ⟨R.daggerLie P.positive, (P.mem_fixedSubalgebra_iff_rankOneCartanWall hh hα b hb _).mpr
    ⟨0, 0, 1, 0, by simp, by simp⟩⟩

/-- The coroot in the fixed Lie algebra. -/
def rankOneWallCoroot : K :=
  ⟨(P.coroot : R.lieAlgebra),
    R.mem_fixedSubalgebra.mpr ((R.mem_cartanSubgroup.mp b.property) _ P.coroot.property)⟩

local notation "J" => rankOneRootKernelInclusion (α := α) (b := b)
local notation "E" => P.rankOneWallPositive hh hα hb
local notation "F" => P.rankOneWallNegative hh hα hb
local notation "H" => P.rankOneWallCoroot (b := b)

/-- The split triple with values in the fixed Lie algebra. -/
theorem rankOneWallIsSl2Triple : IsSl2Triple H E F :=
  ⟨fun hz => P.isSl2Triple.h_ne_zero (congrArg Subtype.val hz),
    Subtype.ext P.isSl2Triple.lie_e_f, Subtype.ext P.isSl2Triple.lie_h_e_nsmul,
    Subtype.ext P.isSl2Triple.lie_h_f_nsmul⟩

include P hh hα hb in
/-- The common root kernel is central in the fixed Lie algebra. -/
theorem rankOneRootKernelInclusion_lie_eq_zero (Z : rankOneRootKernel α) (X : K) :
    ⁅J Z, X⁆ = 0 := by
  obtain ⟨W, u, v, y, _, hX⟩ :=
    (P.mem_fixedSubalgebra_iff_rankOneCartanWall hh hα b hb _).mp X.property
  have hZ : (α Z.1).re = 0 := Z.property
  apply Subtype.ext
  change ⁅(Z.1 : R.lieAlgebra), (X : R.lieAlgebra)⁆ = 0
  rw [hX, lie_add, lie_add, lie_add, lie_smul, lie_smul, lie_smul]
  simp [P.positive_bracket, P.negative_bracket, hZ,
    R.lie_eq_zero_of_isCartanSubalgebra hh.1 Z.1.property W.property,
    R.lie_eq_zero_of_isCartanSubalgebra hh.1 Z.1.property P.coroot.property]

/-- Combine the central and split triple coordinates in the fixed Lie algebra. -/
def rankOneWallCoordinateMap : (rankOneRootKernel α × (Fin 3 → ℝ)) →ₗ[ℝ] K :=
  let t := P.rankOneWallIsSl2Triple hh hα hb
  (J).coprod ((t.toLieSubalgebra ℝ).toSubmodule.subtype.comp t.nullCoordinateMap)

@[simp]
theorem rankOneWallCoordinateMap_apply (Z : rankOneRootKernel α) (x : Fin 3 → ℝ) :
    P.rankOneWallCoordinateMap hh hα hb (Z, x) = J Z + (x 0 • E + x 1 • F + x 2 • H) :=
  rfl

/-- The common root kernel and split triple span the fixed Lie algebra. -/
theorem rankOneWallCoordinateMap_surjective :
    Function.Surjective (P.rankOneWallCoordinateMap hh hα hb) := by
  intro X
  obtain ⟨Z, u, v, y, hZ, hX⟩ :=
    (P.mem_fixedSubalgebra_iff_rankOneCartanWall hh hα b hb _).mp X.property
  refine ⟨(⟨Z, hZ⟩, ![u, v, y]), Subtype.ext ?_⟩
  exact hX.symm

/-- In the fixed Lie algebra, the invariant form is the orthogonal sum of its
central restriction and the split rank-one form. -/
theorem rankOneWallCoordinateMap_pairing (B : LinearMap.BilinForm ℝ K)
    (hB : B.lieInvariant K) (hs : B.IsSymm) (Z W : rankOneRootKernel α) (x y : Fin 3 → ℝ) :
    B (P.rankOneWallCoordinateMap hh hα hb (Z, x))
        (P.rankOneWallCoordinateMap hh hα hb (W, y)) =
      B (J Z) (J W) + B E F * (x 0 * y 1 + x 1 * y 0 + 2 * x 2 * y 2) := by
  let t := P.rankOneWallIsSl2Triple hh hα hb
  have hZ (U : rankOneRootKernel α) (X : K) : ⁅X, J U⁆ = 0 := by
    rw [← lie_skew, P.rankOneRootKernelInclusion_lie_eq_zero hh hα hb, neg_zero]
  have he (U : rankOneRootKernel α) : B E (J U) = 0 := by
    have h := hB H E (J U)
    rw [t.lie_h_e_smul ℝ, hZ, map_zero, neg_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    linarith
  have hf (U : rankOneRootKernel α) : B F (J U) = 0 := by
    have h := hB H F (J U)
    rw [t.lie_lie_smul_f ℝ, hZ, map_zero, neg_zero, map_neg, LinearMap.neg_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at h
    linarith
  have hh₀ (U : rankOneRootKernel α) : B H (J U) = 0 := by
    have h := hB E F (J U)
    rwa [t.lie_e_f, hZ, map_zero, neg_zero] at h
  have hcross (U : rankOneRootKernel α) (z : Fin 3 → ℝ) :
      B (t.nullCoordinateMap z : K) (J U) = 0 := by
    change B (z 0 • E + z 1 • F + z 2 • H) (J U) = 0
    simp [he, hf, hh₀]
  change B (J Z + (t.nullCoordinateMap x : K)) (J W + (t.nullCoordinateMap y : K)) = _
  simp only [map_add, LinearMap.add_apply, hcross, hs.eq (J Z) (t.nullCoordinateMap y : K),
    zero_add, add_zero, t.apply_nullCoordinateMap B hB hs]

/-- Nondegeneracy on the fixed Lie algebra forces a nonzero opposite-root pairing. -/
theorem rankOneWallOppositePairing_ne_zero (B : LinearMap.BilinForm ℝ K)
    (hB : B.lieInvariant K) (hs : B.IsSymm) (hND : B.Nondegenerate) : B E F ≠ 0 := by
  intro hc
  apply (P.rankOneWallIsSl2Triple hh hα hb).e_ne_zero
  apply hND.1 E
  intro X
  obtain ⟨⟨Z, x⟩, rfl⟩ := P.rankOneWallCoordinateMap_surjective hh hα hb X
  simpa [hc] using P.rankOneWallCoordinateMap_pairing hh hα hb B hB hs 0 Z ![1, 0, 0] x

/-- The central coordinates and the three null coordinates identify the fixed Lie algebra. -/
def rankOneWallCoordinateEquiv (B : LinearMap.BilinForm ℝ K)
    (hB : B.lieInvariant K) (hs : B.IsSymm) (hND : B.Nondegenerate) :
    (rankOneRootKernel α × (Fin 3 → ℝ)) ≃ₗ[ℝ] K := by
  apply LinearEquiv.ofBijective (P.rankOneWallCoordinateMap hh hα hb)
  refine ⟨?_, P.rankOneWallCoordinateMap_surjective hh hα hb⟩
  rintro ⟨Z, x⟩ ⟨W, y⟩ hxy
  have hpair (z : Fin 3 → ℝ) :
      x 0 * z 1 + x 1 * z 0 + 2 * x 2 * z 2 = y 0 * z 1 + y 1 * z 0 + 2 * y 2 * z 2 := by
    apply mul_left_cancel₀ (P.rankOneWallOppositePairing_ne_zero hh hα hb B hB hs hND)
    have hx := P.rankOneWallCoordinateMap_pairing hh hα hb B hB hs Z 0 x z
    have hy := P.rankOneWallCoordinateMap_pairing hh hα hb B hB hs W 0 y z
    rw [hxy] at hx
    simpa using hx.symm.trans hy
  have hcoords : x = y := by
    funext j
    fin_cases j
    · simpa using hpair ![0, 1, 0]
    · simpa using hpair ![1, 0, 0]
    · simpa using hpair ![0, 0, 1]
  subst y
  simp only [rankOneWallCoordinateMap_apply, add_left_inj] at hxy
  refine Prod.ext ?_ rfl
  exact Subtype.ext (Subtype.ext (congrArg (fun z : K => (z : R.lieAlgebra)) hxy))

@[simp]
theorem rankOneWallCoordinateEquiv_apply (B : LinearMap.BilinForm ℝ K)
    (hB : B.lieInvariant K) (hs : B.IsSymm) (hND : B.Nondegenerate)
    (Z : rankOneRootKernel α) (x : Fin 3 → ℝ) :
    P.rankOneWallCoordinateEquiv hh hα hb B hB hs hND (Z, x) =
      J Z + (x 0 • E + x 1 • F + x 2 • H) := rfl

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
