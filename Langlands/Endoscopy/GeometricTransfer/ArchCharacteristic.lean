import Langlands.Endoscopy.GeometricTransfer.ArchJordanLimits
import Langlands.Endoscopy.GeometricTransfer.ArchParameter
import Langlands.Endoscopy.GeometricTransfer.ArchStablePartition
import Langlands.Endoscopy.GeometricTransfer.ArchLevi
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth

/-! # Smooth characteristic polynomial parameters for orbital quotients -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.Endoscopy.GeometricTransfer.CentralChart
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean ArchIntegrals
open Langlands.AlgebraicGeometry.PointTopology
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {n : ℕ}

private theorem charpoly_smooth (k : ℕ) :
    ContDiff ℝ ∞ fun A : Matrix (Fin n) (Fin n) F => A.charpoly.coeff k := by
  let L : Matrix (Fin n) (Fin n) F →ₗ[ℝ] (Fin n × Fin n → F) :=
    { toFun := fun A ij => A ij.1 ij.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp (P : MvPolynomial (Fin n × Fin n) F) :
      ContDiff ℝ ∞ fun x => MvPolynomial.eval x P := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval_C]
      exact contDiff_const
    | add P Q hP hQ => simpa only [map_add] using hP.add hQ
    | mul_X P s hP =>
      simpa only [map_mul, MvPolynomial.eval_X] using hP.mul (contDiff_apply ℝ (fun _ => F) s)
  let P := MvPolynomial.map (Int.castRingHom F) ((Matrix.charpoly.univ ℤ (Fin n)).coeff k)
  have he : (fun A : Matrix (Fin n) (Fin n) F => A.charpoly.coeff k) =
      (fun x => MvPolynomial.eval x P) ∘ L := by
    funext A
    dsimp only [Function.comp_apply, P]
    rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, Matrix.charpoly.univ_coeff_eval₂Hom]
    rfl
  rw [he]
  exact (hp P).comp L.toContinuousLinearMap.contDiff

variable {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

section Pull
variable (c : CentralChart α) (ρ : MatrixRepresentation G (Fin n))
  {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  [LocallyCompactSpace X] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [ChartedSpace V X] [LieGroup 𝓘(ℝ, V) ∞ X]

/-- Pullback by a continuous homomorphism is smooth even when the group
downstairs has no specified real Lie charts. -/
theorem coordinates_smooth (π : X →* rationalPoints G) (hπ : Continuous π) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, Fin n → F) ∞ (c.coordinates ρ ∘ π) := by
  let A := Matrix (Fin n) (Fin n) F
  let τ := ρ.rationalMatrix.comp π
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have ht : Continuous τ := Units.isOpenEmbedding_val.continuous_iff.mpr
    (ρ.rationalMatrixContinuousMap.continuous.comp hπ)
  have hτ := Langlands.LinearLieGroup.finiteDimensionalUnitHomSmooth V X A Measure.haar τ ht
  let B := (ρ.rationalMatrix c.base⁻¹).val
  have hp : ContDiff ℝ ∞ (fun M : A => fun i : Fin n => (M * B - 1).charpoly.coeff i) :=
    contDiff_pi.mpr fun i => (charpoly_smooth (i : ℕ)).comp
      ((contDiff_id.mul contDiff_const).sub contDiff_const)
  have he : c.coordinates ρ ∘ π =
      (fun M : A => fun i : Fin n => (M * B - 1).charpoly.coeff i) ∘
        (fun x => (τ x).val) := by
    funext x i
    simp only [Function.comp_apply, coordinates, characteristic, map_mul, Units.val_mul]
    rfl
  rw [he]
  exact hp.contMDiff.comp (Units.contMDiff_val.comp hτ)

end Pull

theorem coordinates_smooth_map [LocallyOfFiniteType J.X.hom]
    (c : CentralChart α) (ρ : MatrixRepresentation G (Fin n))
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
    [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (π : rationalPoints J →* rationalPoints G) (hπ : Continuous π) :
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, Fin n → F) ∞ (c.coordinates ρ ∘ π) := by
  let _ := rationalPoint_locallyCompactSpace F J
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints J) 𝓘(ℝ, W)
  exact c.coordinates_smooth ρ W π hπ

section Source
variable [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  (c : CentralChart α) (ρ : MatrixRepresentation G (Fin n)) (hρ : IsClosedSubgroup ρ)
  (D : SourceData α) (M : Neutral D) (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [ChartedSpace V (rationalPoints G)]
  [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)] (h : SourceConverges D V)

/-- The parameter with cutoffs for all finite subsets of the coordinate space. -/
def source : ArchOrbital.Parameter (ArchIntegrals.invariant D M V h) (Fin n → F) :=
  sourceParameter D M V h (c.coordinates ρ)
    (c.coordinates_smooth_map ρ V (MonoidHom.id _) continuous_id)
    (fun p x => (SupportParameter.central_finite c ρ hρ).conj p.val x)

include hρ in
theorem source_smooth : (ArchIntegrals.invariant D M V h).SmoothParameter (overSemisimple α {c.base})
    (fun p : Regular α => c.coordinates ρ p.val) := by
  rw [← c.coordinates_fiber ρ hρ]
  exact invariant_parameter D M V h (c.coordinates ρ)
    (c.coordinates_smooth_map ρ V (MonoidHom.id _) continuous_id)
    (fun p x => (SupportParameter.central_finite c ρ hρ).conj p.val x)

end Source

section Target
variable [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] [IsAffineHom H.X.hom]
  (c : CentralChart θ) (ρ : MatrixRepresentation H (Fin n)) (hρ : IsClosedSubgroup ρ)
  (S : StableData E) (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)]
  [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] (k : StableConverges S W)
  (T : ∀ p : Regular φ, StableRepresentatives φ p)

/-- The downstairs central fiber with the smoothness needed upstairs. -/
def target (E : Auxiliary θ φ) : TargetFibers E W (Fin n → F) {0} {c.base} where
  value := c.coordinates ρ
  continuous := c.coordinates_continuous ρ
  smooth := c.coordinates_smooth_map ρ W E.project E.continuous_project
  invariant p x := (SupportParameter.central_finite c ρ hρ).conj (E.project p.val) x
  constant _ _ h := c.coordinates_geometric ρ (E.geometric_project h)
  jordan := c.coordinates_jordan ρ E.downstairs.isConnectedReductive
  mem t ht := by
    change t ∈ ({c.base} : Set (rationalPoints H)) ↔ t ∈ c.coordinates ρ ⁻¹' {0}
    rw [c.coordinates_fiber ρ hρ, overSemisimple_eq_preimage E.downstairs.isConnectedReductive,
      mem_preimage, (jordanBase_fixed_iff E.downstairs.isConnectedReductive θ).mpr ht]

include hρ in
theorem auxiliary_smooth : (upstairs S W k).SmoothParameter
    (E.project ⁻¹' overSemisimple θ {c.base})
    (fun p : Regular φ => c.coordinates ρ (E.project p.val)) := by
  rw [← c.coordinates_fiber ρ hρ]
  let B := c.target ρ hρ W E
  exact upstairs_parameter S W k B.value B.continuous B.smooth B.invariant

include hρ in
theorem stable_smooth : (stableSpace S W k T).SmoothParameter
    (E.project ⁻¹' overSemisimple θ {c.base})
    (fun p : Regular φ => c.coordinates ρ (E.project p.val)) := by
  rw [← c.coordinates_fiber ρ hρ]
  let B := c.target ρ hρ W E
  exact stable_parameter S W k T B.value B.continuous B.smooth B.invariant B.constant

end Target
end Langlands.Endoscopy.GeometricTransfer.CentralChart
