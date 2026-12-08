import Langlands.Group.StarPolarRealization
import Langlands.Representation.Archimedean.StarPolarIsotypicIdentity
import Langlands.Representation.RealReductive.PolarFactors
import Langlands.Representation.RealReductive.Representation
import Langlands.Representation.Unitary.FiniteIsotypicAdmissibility
import Langlands.Representation.Unitary.IsotypicPolynomialIdentityAdmissibility

/-!
# Admissibility of irreducible unitary actions

The regular matrix realization has a star-closed polar image. Its
unitary preimage is the Cartan fixed subgroup.
-/

noncomputable section

open Matrix MeasureTheory Topology
open scoped ComplexOrder MatrixOrder

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Archimedean Langlands.Group.MatrixPolarCompact
  Langlands.Group.StarPolarCyclic Langlands.LinearLieGroup

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "ι" => Fin (Module.finrank ℝ 𝔸)

/-- The regular matrix realization, with its entries viewed in `ℂ`. -/
def complexMatrixRealization : G →* Matrix ι ι ℂ :=
  complexMatrixHom R.matrixRealization

theorem isEmbedding_complexMatrixRealization : IsEmbedding R.complexMatrixRealization :=
  isEmbedding_complexMatrixHom _ R.isClosedEmbedding_matrixRealization

theorem isStarPolar_complexMatrixRealization : IsStarPolar (Set.range R.complexMatrixRealization) := by
  apply isStarPolar_range_complexMatrixHom _ R.isClosedEmbedding_matrixRealization
    R.exists_matrixRealization_eq_star
  intro g
  obtain ⟨k, a, hk, ha, h⟩ := R.exists_polar g⁻¹
  have hquot : g * k = a⁻¹ := by
    calc
      g * k = g * (k * a) * a⁻¹ := by group
      _ = a⁻¹ := by rw [← h, mul_inv_cancel, one_mul]
  refine ⟨k⁻¹, ?_, ?_⟩
  · apply (mem_unitarySubgroup R.matrixRealization k⁻¹).mp
    rw [R.unitarySubgroup_matrixRealization]
    exact R.maximalCompact.inv_mem hk
  · rw [inv_inv, hquot, map_inv, GeneralLinearGroup.coe_inv]
    exact ha.inv

theorem unitaryPreimage_complexMatrixRealization :
    unitaryPreimage R.complexMatrixRealization = R.maximalCompact := by
  rw [← R.unitarySubgroup_matrixRealization]
  ext g
  rw [mem_unitaryPreimage, mem_unitarySubgroup]
  let M : Matrix ι ι ℝ := (R.matrixRealization g).val
  change M.map rclikeToComplex ∈ unitaryGroup ι ℂ ↔ M ∈ unitaryGroup ι ℝ
  simp only [mem_unitaryGroup_iff', star_eq_conjTranspose,
    ← conjTranspose_map_rclikeToComplex, ← Matrix.map_mul]
  rw [← Matrix.map_one (rclikeToComplex (k := ℝ)) (map_zero _) (map_one _)]
  exact (Matrix.map_injective (RingHom.injective (rclikeToComplex (k := ℝ)))).eq_iff

/-- An irreducible unitary Hilbert action is admissible on the Cartan fixed subgroup. -/
theorem isAdmissible_of_isIrreducible_isUnitary (π : HilbertRepresentation G)
    (hirr : π.IsIrreducible) (hunit : π.IsUnitary) :
    Archimedean.IsAdmissible π.action R.maximalCompact := by
  let : NormedRing 𝔸 := moduleNormedRing 𝔸
  let : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
  let : T2Space G := R.isEmbedding_complexMatrixRealization.t2Space
  let : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  let : SecondCountableTopology G := R.isEmbedding_complexMatrixRealization.secondCountableTopology
  let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have hPI := (hasIsotypicPolynomialIdentities_of_isStarPolar R.complexMatrixRealization
    R.isEmbedding_complexMatrixRealization R.isStarPolar_complexMatrixRealization).2 μ
  rw [R.unitaryPreimage_complexMatrixRealization] at hPI
  have hcont (x : π.Space) : Continuous fun g => π.action g x :=
    π.continuous_action.comp (continuous_id.prodMk continuous_const)
  apply finiteIsotypicAdmissibility π.action R.maximalCompact hunit hcont
  exact IsotypicOccurrence.isotypicPolynomialIdentityAdmissibility μ R.maximalCompact
    hPI π.action hunit hcont hirr

end Langlands.RealReductive.RealReductiveGroup
