import Langlands.Representation.RealReductive.UnitaryCentralizerDensity
import Langlands.Representation.RealReductive.UnitaryCentralizerExponentialDescent

/-!
# Centralizer orbital integrals in unitary block coordinates

The centralizer integrals in exponential descent are Lie-algebra integrals
over the product of its unitary eigenvalue blocks. The matrix test restricts
to the block diagonal algebra, and the change of variables preserves the
trace density of the measure.
-/

open Filter Function MeasureTheory MeasureTheory.Measure Topology
open Langlands.TraceFormula
open scoped ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Z" γ:max => (pointCentralizer ι n p γ)

/-- Diagonal angles ordered within their eigenvalue fibers. -/
abbrev UnitaryBlockAngles (a : ι → Fin n → ℂ) :=
  ∀ i, ∀ c : UnitaryCluster (a i), Fin (unitaryClusterSize (a i) c) → ℝ

variable (a : ι → Fin n → ℂ)

/-- Reindex the original angles by the ordered eigenvalue blocks. -/
def unitaryBlockAngleEquiv : Angles ≃L[ℝ] UnitaryBlockAngles a :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun θ i c k => θ (i, unitaryClusterCoordinates (a i) ⟨c, k⟩)
      invFun := fun θ q =>
        let k := (unitaryClusterCoordinates (a q.1)).symm q.2
        θ q.1 k.1 k.2
      left_inv := by
        intro θ
        ext q
        simp
      right_inv := by
        intro θ
        funext i c k
        exact congrArg (fun q : Σ c : UnitaryCluster (a i), Fin (unitaryClusterSize (a i) c) =>
          θ i q.1 q.2) ((unitaryClusterCoordinates (a i)).symm_apply_apply ⟨c, k⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The imaginary diagonals in the ordered eigenvalue blocks. -/
def unitaryBlockAngleMatrices (x : UnitaryBlockAngles a) : UnitaryProductBlockMatrices a :=
  fun i c => Matrix.diagonal fun k => (x i c k : ℂ) * Complex.I

theorem unitaryProductBlockEmbedding_angleMatrices (x : Angles) :
    unitaryProductBlockEmbedding a (unitaryBlockAngleMatrices a (unitaryBlockAngleEquiv a x)) =
      torusAngleMap ι n x := by
  funext i
  ext j k
  obtain ⟨⟨c, l⟩, rfl⟩ := (unitaryClusterCoordinates (a i)).surjective j
  obtain ⟨⟨d, m⟩, rfl⟩ := (unitaryClusterCoordinates (a i)).surjective k
  rw [unitaryProductBlockEmbedding_apply, torusAngleMap_apply]
  by_cases h : c = d
  · subst d
    rw [unitaryBlockEmbedding_same, unitaryBlockAngleMatrices, Matrix.diagonal_apply,
      Matrix.diagonal_apply]
    have hiff : unitaryClusterCoordinates (a i) ⟨c, l⟩ =
        unitaryClusterCoordinates (a i) ⟨c, m⟩ ↔ l = m := by simp
    simp only [hiff]
    rfl
  · rw [unitaryBlockEmbedding_different _ _ h, Matrix.diagonal_apply, ite_eq_right]
    intro he
    exact h (congrArg Sigma.fst ((unitaryClusterCoordinates (a i)).injective he))

/-- Integrate a block matrix test over the unitary conjugates of the
imaginary block diagonals. -/
def unitaryBlockLieOrbitalIntegral (η : Measure (unitaryProductBlockAdjoint a p).unitary)
    (F : UnitaryProductBlockMatrices a → ℂ) (x : UnitaryBlockAngles a) : ℂ :=
  ∫ u, F ((u⁻¹).val.val * unitaryBlockAngleMatrices a x * u.val.val) ∂η

/-- Transport a centralizer Lie-algebra integral to the block group with
the pulled-back measure and the restricted matrix test. -/
theorem unitaryCentralizerLieAngleIntegral_eq_blockLieOrbitalIntegral {z : G}
    (ha : ∀ i, unitaryMatrices ι n p z i = Matrix.diagonal (a i))
    (η : Measure (Z z)) (F : A → ℂ) (x : Angles) :
    unitaryCentralizerLieAngleIntegral z η F x =
      unitaryBlockLieOrbitalIntegral a (η.map (unitaryProductBlockCentralizerEquiv ha).symm)
        (F ∘ unitaryProductBlockEmbedding a) (unitaryBlockAngleEquiv a x) := by
  let e := unitaryProductBlockCentralizerEquiv ha
  let g (u : (unitaryProductBlockAdjoint a p).unitary) :=
    (F ∘ unitaryProductBlockEmbedding a) ((u⁻¹).val.val *
      unitaryBlockAngleMatrices a (unitaryBlockAngleEquiv a x) * u.val.val)
  symm
  change (∫ u, g u ∂η.map e.symm.toHomeomorph.toMeasurableEquiv) =
    unitaryCentralizerLieAngleIntegral z η F x
  rw [integral_map_equiv e.symm.toHomeomorph.toMeasurableEquiv]
  apply integral_congr_ae (Eventually.of_forall fun h => ?_)
  let u := e.symm h
  have hu : e u = h := e.apply_symm_apply h
  change F (unitaryProductBlockEmbedding a ((u⁻¹).val.val *
    unitaryBlockAngleMatrices a (unitaryBlockAngleEquiv a x) * u.val.val)) =
    F (unitaryMatrices ι n p h.val⁻¹ * torusAngleMap ι n x * unitaryMatrices ι n p h.val)
  rw [map_mul, map_mul, unitaryProductBlockEmbedding_angleMatrices,
    ← unitaryMatrices_productBlockCentralizerEquiv ha,
    ← unitaryMatrices_productBlockCentralizerEquiv ha, map_inv, hu]
  rfl

/-- Restriction to the block diagonal algebra preserves smoothness, compact
support, and the zero value of the test. -/
theorem unitaryProductBlockTest {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hK : HasCompactSupport F) :
    ContDiff ℝ ∞ (F ∘ unitaryProductBlockEmbedding a) ∧
      HasCompactSupport (F ∘ unitaryProductBlockEmbedding a) ∧
      (F ∘ unitaryProductBlockEmbedding a) 0 = F 0 := by
  let L := (unitaryProductBlockEmbedding a).toLinearMap
  have he : IsClosedEmbedding (unitaryProductBlockEmbedding a) :=
    L.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr
      (unitaryProductBlockEmbedding_isEmbedding a).injective)
  exact ⟨hF.comp L.toContinuousLinearMap.contDiff, hK.comp_isClosedEmbedding he,
    by rw [comp_apply, map_zero]⟩

variable [DecidableEq ι]

/-- The ambient regular group integral near a collision point is one
block Lie-algebra integral with the same trace density as the given
centralizer measure. -/
theorem exists_unitaryBlockLieOrbitalDescent {μ : Measure G} [IsHaarMeasure μ]
    {c : ℝ} {θ₀ : Angles} (Mz : OrbitMeasures ι n p μ (torusPoint ι n p θ₀) c)
    {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    let d (i : ι) (k : Fin n) : ℂ := circlePoint (θ₀ (i, k))
    ∃ (η : Measure (unitaryProductBlockAdjoint d p).unitary),
      η.IsHaarMeasure ∧ HasUnitaryProductBlockTraceDensity d p η c ∧
      ∃ F : UnitaryProductBlockMatrices d → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
        F 0 = orbitalIntegral (torusPoint ι n p θ₀) Mz.quotient f ∧
        ∀ᶠ x in 𝓝 (0 : Angles), vandermonde ι n (θ₀ + x) ≠ 0 →
          unitaryBlockLieOrbitalIntegral d η F (unitaryBlockAngleEquiv d x) =
            torusOrbitGroupIntegral μ f (θ₀ + x) := by
  dsimp only
  let d (i : ι) (k : Fin n) : ℂ := circlePoint (θ₀ (i, k))
  have hdiag (i : ι) :
      unitaryMatrices ι n p (torusPoint ι n p θ₀) i = Matrix.diagonal (d i) := rfl
  let e := unitaryProductBlockCentralizerEquiv hdiag
  let η := Mz.centralizer.map e.symm
  let : Mz.centralizer.IsHaarMeasure := Mz.haar
  have hη : η.IsHaarMeasure := e.symm.isHaarMeasure_map Mz.centralizer
  have hηd : HasUnitaryProductBlockTraceDensity d p η c :=
    (hasTraceDensity_iff_unitaryProductBlockTraceDensity hdiag Mz.centralizer c).mp Mz.density
  obtain ⟨F, hF, hK, hF₀, hnear⟩ := exists_unitaryCentralizerExponentialDescent Mz hf
  obtain ⟨hF', hK', hF₀'⟩ := unitaryProductBlockTest d hF hK
  refine ⟨η, hη, hηd, F ∘ unitaryProductBlockEmbedding d, hF', hK', hF₀'.trans hF₀, ?_⟩
  filter_upwards [hnear] with x hx hreg
  exact (unitaryCentralizerLieAngleIntegral_eq_blockLieOrbitalIntegral d hdiag _ F x).symm.trans
    (hx hreg)

end

end Langlands.RealReductive
