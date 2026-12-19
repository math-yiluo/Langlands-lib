import Langlands.Endoscopy.Weighted.HyperspecialExponential.Kernel
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Rational.SpectralFamilyBound
import Langlands.GroupScheme.IntegralModel.MaximalCompact
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.BruhatTits.RationalPoints.AdjointImageBoundedTransfer
import Langlands.BruhatTits.RationalPoints.AdjointNormKernelBoundedPreimage
import Langlands.BruhatTits.RationalPoints.BoundedSubgroupNormKernel
import Langlands.LocalField.IntegralMatrixReduction

/-! # Detecting integral points by the adjoint representation and characters -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.IntegralExponential

open GroupScheme GroupScheme.Lie IntegralMatrixReduction Plancherel
open Langlands.AlgebraicGeometry.PointTopology Langlands.BruhatTits.RationalPoints

variable {F : Type u} [Field F] [ValuativeRel F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d) F

private def integralSubgroup (ρ : MatrixRepresentation G (Fin d)) :
    Subgroup (rationalPoints G) where
  carrier := {g | IsIntegralMatrix (ρ.rationalMatrix g : Mat) ∧
    IsIntegralMatrix (ρ.rationalMatrix g⁻¹ : Mat)}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, inv_one, map_one, Units.val_one]
    exact ⟨isIntegralMatrix_one, isIntegralMatrix_one⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    simp only [Set.mem_ofPred_eq, mul_inv_rev, map_mul, Units.val_mul]
    exact ⟨hx.mul hy, hy'.mul hx'⟩
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨hx', by rwa [inv_inv]⟩

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsAffineHom G.X.hom] (hG : IsConnectedReductive G) (c : FiniteCoordinates G d)

include hG c in
private theorem bounded_of_integral [IsAffine G.X.left] (L : Subgroup (rationalPoints G))
    (hL : L ≤ integralSubgroup (adjointRepresentation c))
    (hn : L ≤ rationalCommonNormKernel G) :
    IsAlgebraicallyBounded F G.X (L : Set (rationalPoints G)) := by
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence F G hG
  let : IsAffineHom A.X.hom := hq.isAdjoint.isSemisimple.isConnectedReductive.isAffineHom
  let : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  let : IsAffineHom (GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
    GeneralLinear.isAffineHom_groupScheme _ _
  let : IsAffine (GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.left :=
    GeneralLinear.isAffine_groupScheme _ _
  let : Smooth (GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
    GeneralLinear.smoothStatement _ _
  have hb : (adjointRepresentation c).HasBoundedRationalEntries (L : Set (rationalPoints G)) := by
    intro i j
    exact ⟨1, one_ne_zero, fun g hg => (valuation F).vle_one_iff.mpr ((hL hg).1 i j)⟩
  have him := (adjointRepresentation c).isAlgebraicallyBounded_image_of_entries _
    (fun _ h => L.inv_mem h) hb
  have ha := isAlgebraicallyBounded_adjoint_image_of_kernel_eq_center q hq
    (adjointRepresentation c) (kernel_eq_center c) (L : Set (rationalPoints G)) him
  apply (isAlgebraicallyBounded_adjoint_preimage_inter_normKernel G hG A q hq _ ha).mono
  exact fun g hg => ⟨⟨g, hg, rfl⟩, hn hg⟩

include hG in
/-- In coordinates where the model's points act integrally, the adjoint
matrix and its inverse, together with unit character values, detect the
integral points. -/
theorem mem_integralPoints (M : IntegralModel ↥𝒪[F] F G) (hM : IsReductive M.group)
    (hcoord : ∀ x ∈ M.integralPoints, ∀ i j,
      ((adjointRepresentation c).rationalMatrix x : Mat) i j ∈ 𝒪[F])
    {g : rationalPoints G} (hn : g ∈ rationalCommonNormKernel G)
    (hg : (∀ i j, ((adjointRepresentation c).rationalMatrix g : Mat) i j ∈ 𝒪[F]) ∧
      (∀ i j, (↑((adjointRepresentation c).rationalMatrix g)⁻¹ : Mat) i j ∈ 𝒪[F])) :
    g ∈ M.integralPoints := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let L := integralSubgroup (adjointRepresentation c) ⊓ rationalCommonNormKernel G
  have hmax := IntegralModel.maximalCompactStatement F G hG M
    (hM.isConnectedReductive_algebraMap 𝓀[F])
  have hle : M.integralPoints ≤ L :=
    le_inf (fun x hx => ⟨hcoord x hx, hcoord x⁻¹ (inv_mem hx)⟩)
      (compactSubgroup_le_rationalCommonNormKernel G M.integralPoints hmax.1)
  have hb := bounded_of_integral hG c L inf_le_left inf_le_right
  have hcl := hmax.2 L.topologicalClosure (hb.isCompact_closure G.X)
    (hle.trans L.le_topologicalClosure)
  apply (L.le_topologicalClosure.trans hcl.le)
  exact ⟨⟨hg.1, by rw [map_inv]; exact hg.2⟩, hn⟩

end Langlands.Endoscopy.Weighted.IntegralExponential
