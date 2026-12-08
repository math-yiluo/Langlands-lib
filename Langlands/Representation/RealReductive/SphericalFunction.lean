import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Spherical
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.IwasawaDecomposition
import Langlands.Representation.RealReductive.MaximalCompactProof
import Langlands.Representation.RealReductive.SplitComponent

/-!
# Harish-Chandra's spherical function and Cartan length

For the Iwasawa decomposition in `ANK` order, `sphericalXi` integrates
`exp (ρ (H (k * g)))` over the maximal compact subgroup with normalized Haar
measure. The functional `ρ` is half the trace of the adjoint action on the
positive restricted root spaces. See Wallach (1988), 3.6.1(3) and 4.5.3.

The length `cartanLength` is the norm of the logarithmic factor in the
polar Cartan decomposition, using the positive trace form on the ambient
real algebra.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- Iwasawa coordinates for the positive restricted roots determined by `direction`.
The inverse homeomorphism furnishes the logarithmic `A`-projection. -/
structure IwasawaCoordinates where
  split : LieSubalgebra ℝ R.lieAlgebra
  isMaximalAbelian : R.IsMaximalAbelianSubspace split
  direction : split
  isRegular : R.IsRestrictedRegular split direction
  homeomorph : (split × R.iwasawaNilpotentSpace (direction : R.lieAlgebra) × R.maximalCompact) ≃ₜ G
  homeomorph_eq_iwasawaMap : ⇑homeomorph = R.iwasawaMap split direction

variable {R}

namespace IwasawaCoordinates

variable (d : R.IwasawaCoordinates)

/-- The first coordinate of the inverse to Iwasawa multiplication in `ANK` order. -/
def projection (g : G) : d.split :=
  (d.homeomorph.symm g).1

private theorem ad_mem_nilpotentSpace (X : d.split) {Y : R.lieAlgebra}
    (hY : Y ∈ R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)) :
    ⁅(X : R.lieAlgebra), Y⁆ ∈ R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra) := by
  have hcomm : ⁅(d.direction : R.lieAlgebra), (X : R.lieAlgebra)⁆ = 0 :=
    congrArg Subtype.val (d.isMaximalAbelian.prop.2.trivial d.direction X)
  let n₀ := R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)
  let aX := LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)
  have hinv : n₀ ≤ n₀.comap aX := by
    change (⨆ μ : {μ : ℝ // 0 < μ},
        (LieAlgebra.ad ℝ R.lieAlgebra (d.direction : R.lieAlgebra)).eigenspace μ.val) ≤ n₀.comap aX
    refine iSup_le fun μ Z hZ => ?_
    refine le_iSup (fun ν : {t : ℝ // 0 < t} =>
      (LieAlgebra.ad ℝ R.lieAlgebra (d.direction : R.lieAlgebra)).eigenspace ν.val) μ ?_
    change ⁅(X : R.lieAlgebra), Z⁆ ∈
      (LieAlgebra.ad ℝ R.lieAlgebra (d.direction : R.lieAlgebra)).eigenspace μ.val
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hZ ⊢
    rw [leibniz_lie, hcomm, zero_lie, zero_add, hZ, lie_smul]
  exact hinv hY

private def nilpotentAd :
    d.split →ₗ[ℝ] Module.End ℝ (R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)) where
  toFun X := (LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)).restrict
    (fun _ hY => d.ad_mem_nilpotentSpace X hY)
  map_add' X Z := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    exact add_lie (X : R.lieAlgebra) (Z : R.lieAlgebra) (Y : R.lieAlgebra)
  map_smul' c X := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    exact smul_lie c (X : R.lieAlgebra) (Y : R.lieAlgebra)

/-- Half the trace of `ad X` on the sum of the positive restricted root spaces, so each
root contributes with its multiplicity. -/
def rho : d.split →ₗ[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • (LinearMap.trace ℝ _).comp d.nilpotentAd

end IwasawaCoordinates

section Spherical

local instance : CompactSpace R.maximalCompact :=
  isCompact_iff_compactSpace.mp R.isMaximalCompact.1

local instance : MeasurableSpace R.maximalCompact := borel _
local instance : BorelSpace R.maximalCompact := ⟨rfl⟩

/-- The elementary spherical function at spectral parameter zero, following
Wallach (1988), 3.6.1(3) and 4.5.3. -/
def sphericalXi (d : R.IwasawaCoordinates) (g : G) : ℝ :=
  ∫ k : R.maximalCompact, Real.exp (d.rho (d.projection ((k : G) * g)))
    ∂HarishChandraSchwartz.normalizedHaar R.maximalCompact

theorem sphericalXi_pos (d : R.IwasawaCoordinates) (g : G) : 0 < sphericalXi d g := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have hp : Continuous d.projection := continuous_fst.comp d.homeomorph.symm.continuous
  have hf : Continuous (fun k : R.maximalCompact => d.rho (d.projection ((k : G) * g))) :=
    d.rho.continuous_of_finiteDimensional.comp (hp.comp (continuous_subtype_val.mul_const g))
  exact integral_exp_pos
    (hf.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

end Spherical

variable (R)

private def cartanHomeomorph : (R.maximalCompact × R.pSpace) ≃ₜ G :=
  (cartanDecomposition 𝔸 G R).1.choose

private theorem cartanHomeomorph_eq : ⇑R.cartanHomeomorph = R.cartanMap :=
  (cartanDecomposition 𝔸 G R).1.choose_spec

/-- The length of the `𝔭`-coordinate in the Cartan decomposition. The squared
norm of `X` is the trace of left multiplication by `X† * X`. -/
def cartanLength (g : G) : ℝ :=
  let X := (((R.cartanHomeomorph.symm g).2 : R.lieAlgebra) : 𝔸)
  Real.sqrt (LinearMap.trace ℝ 𝔸 (Algebra.lmul ℝ 𝔸 (R.dagger X * X)))

theorem cartanLength_nonneg (g : G) : 0 ≤ R.cartanLength g :=
  Real.sqrt_nonneg _

theorem cartanLength_cartanMap (k : R.maximalCompact) (X : R.pSpace) :
    R.cartanLength (R.cartanMap (k, X)) =
      Real.sqrt (LinearMap.trace ℝ 𝔸
        (Algebra.lmul ℝ 𝔸 (R.dagger (X : R.lieAlgebra) * (X : R.lieAlgebra)))) := by
  rw [← R.cartanHomeomorph_eq]
  simp only [cartanLength, Homeomorph.symm_apply_apply]

end Langlands.RealReductive.RealReductiveGroup
