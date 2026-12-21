import Langlands.Endoscopy.Weighted.ToralCellDescent
import Langlands.Endoscopy.Weighted.LocalFaceChart
import Langlands.Endoscopy.Weighted.LocalFaceIntegral
import Langlands.Endoscopy.Weighted.LocalLieFamilyProof
import Langlands.Endoscopy.Weighted.ChartDiscriminant
import Langlands.GroupScheme.Rational.NestedParabolicFromRootSigns
import Langlands.GroupScheme.Rational.RelativeRootNegationProof

/-! # Toral points and the Iwasawa factor of a rational face weight -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GeometricLie RationalLie Langlands.Ngo
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : LocalLevi π ρ S) {e : V ≃ₗ[ℝ] RealCocharacters D}

local notation "K" => SeparableClosure F
local notation "b₀" => algebraBaseMap F K

namespace LocalLevi

/-- In the common rational torus, inclusion of parabolics reverses inclusion
of their unipotent radicals, also when the torus is nonsplit. -/
theorem radical_le (ν ξ : cocharacterLattice C.P.torus)
    (hp : Dynamic.parabolic (C.torusMap ν) ≤ Dynamic.parabolic (C.torusMap ξ)) :
    C.radical ξ ≤ C.radical ν := by
  suffices hu : Dynamic.unipotent (C.torusMap ξ) ≤ Dynamic.unipotent (C.torusMap ν) from hu _
  have hr := Dynamic.Affine.isRepresentedBy_unipotentHom (C.torusMap ν)
  obtain ⟨_, _, _⟩ := fieldExtension_fpqc F K
  let : Mono (Dynamic.Affine.unipotentHom (C.torusMap ν)).hom.hom := hr.1
  rw [← hr.2, ← SubgroupFunctor.baseChange_le_range_iff (b₀), hr.2]
  have h := SubgroupFunctor.baseChange_mono (b₀) hp
  simp only [torusMap, ← Dynamic.unipotent_baseChange, ← Dynamic.parabolic_baseChange,
    Dynamic.baseChangeCocharacter_comp, ← cocharacterLattice.groupHom_baseChange_dynamic] at h ⊢
  exact Dynamic.unipotent_le_of_parabolic_le_of_rootSigns relativeRootSignInclusions
    relativeRootNegation C.Q.isConnectedReductive _ _
    (C.geometric_maximal.isMaximalSplitTorus C.P.isSplitTorus) _ _ h

variable (h : C.Integral) (ν : cocharacterLattice C.P.torus) (hs : S ⊆ (C.direction ν).zeros)
local notation "λ₀" => C.modelVector h ν

/-- The original Levi maps into the Levi of the integral direction. -/
def faceMap (hs : S ⊆ (C.direction ν).zeros) : C.M ⟶ C.B.cellLevi (λ₀) :=
  (C.B.isRepresentedBy_cellLeviHom (λ₀)).liftOfLE C.i (by
    rw [C.generic_modelVector]
    exact FaceChart.levi_le hs)

theorem faceMap_comp : C.faceMap h ν hs ≫ C.B.cellLeviHom (λ₀) = C.i :=
  (C.B.isRepresentedBy_cellLeviHom (λ₀)).liftOfLE_comp _ _

end LocalLevi

namespace RationalLie

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G) (χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem affine_cell : IsAffineHom (M.cellLevi χ).X.hom := by
  have : IsClosedImmersion (M.cellLeviHom χ).hom.hom.left := M.cellLeviHom_closed χ
  rw [← (M.cellLeviHom χ).hom.hom.w]
  infer_instance

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom] in
theorem finiteType_cell [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType (M.cellLevi χ).X.hom := (M.cellLeviHom_closed χ).locallyOfFiniteType

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem affine_cell_source : IsAffine (M.cellLevi χ).X.left :=
  letI := affine_cell M χ
  isAffine_of_isAffineHom (M.cellLevi χ).X.hom

end RationalLie

namespace LocalLieFamily

attribute [local instance] affine_cell affine_cell_source finiteType_cell

variable {C} (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (b : RegularParameter π ρ S) (c : LeviClasses (U.y b))
local notation "λ₀" => C.modelVector h ν
local notation "X₀" => U.family.data b

/-- Ambient regularity gives a full scheme torus centralizer for every
rational endpoint, regardless of the choice of its representative. -/
theorem toral_point : ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ C.G),
    IsMaximalTorus j ∧ (Lie.elementCentralizer C.G ((X₀).point c).toMul).IsRepresentedBy j := by
  obtain ⟨Z, hz⟩ := toralOrbit_surjective S b.val
  obtain ⟨A⟩ := OrdinaryChart.nonempty U (weylUnitCentralizer _ _) b Z hz
  obtain ⟨g, hg⟩ := A.ambient_conjugate c
  have := C.isAffineHom_ambientTorus
  have hf := full_of_pinning C.Q (weylUnitCentralizer _ _) C.weylG A.ambientTangent
    (C.A.coordinates Z) A.ambientTangent_coordinates
    (C.A.unit_discriminant (toralRegular_of_toralOrbit b hz))
  have he : adjoint C.G K g (extend K C.G ((X₀).point c)).val =
      Lie.targetMapLinear C.Q.inclusion K (Lie.kernelBaseChangeLinearEquiv F K C.Q.torus.toGrp K
        (Additive.ofMul A.ambientTangent)) := by
    rw [hg, ← Lie.kernelBaseChangeLinearEquiv_target F K K]
    rfl
  rw [← he] at hf
  exact (toralConjugation C.G C.Q.torus C.Q.inclusion ((X₀).point c) g C.Q.isMaximalTorus hf).1

/-- Realize the same rational endpoint in the Lie algebra of the face Levi. -/
def facePoint : Space (C.B.cellLevi (λ₀)) :=
  Lie.targetMapLinear (C.faceMap h ν hs) F (endpoint K C.M (U.y b) ((U.orbit b).A.repr c))

theorem facePoint_image : leviLie C.B (λ₀) (U.facePoint h ν hs b c) = (X₀).point c := by
  change Lie.targetMapLinear (C.B.cellLeviHom (λ₀)) F
    (Lie.targetMapLinear (C.faceMap h ν hs) F _) = Lie.targetMapLinear C.i F _
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, C.faceMap_comp]
  rfl

theorem facePoint_cell : ToralCell C.B (λ₀) (U.facePoint h ν hs b c) := by
  refine ⟨C.redG, C.special, ?_⟩
  rw [U.facePoint_image]
  exact U.toral_point b c

/-- The face uses only the Levi component of a decomposition for the integral direction. -/
theorem faceWeight_factor (m : rationalPoints (C.B.cellLevi (λ₀)))
    (t : IntegralModel.subgroupFunctorPoints (Dynamic.unipotent (C.B.genericCocharacter (λ₀))))
    (k : C.B.integralPoints) :
    U.faceWeight ν (rationalPoints.map (C.B.cellLeviHom (λ₀)) m * ((t : rationalPoints C.G) * k)) =
      U.faceWeight ν (rationalPoints.map (C.B.cellLeviHom (λ₀)) m) := by
  rw [← mul_assoc, U.faceWeight_mul_integral ν _ _ k.property]
  let l := rationalPoints.map (C.B.cellLeviHom (λ₀)) m
  have hn : l * (t : rationalPoints C.G) * l⁻¹ ∈ C.radical ν := by
    have ht := (cellDecomposition C.B (λ₀) C.redG C.special).normalizes m _ t.property
    unfold LocalLevi.radical
    rw [← C.generic_modelVector h ν]
    exact ht
  unfold faceWeight
  congr 1
  funext a
  have ha := a.property
  rw [C.chart_range] at ha
  have he := C.height_radical_mul a.val (C.radical_le _ _ ha hn) l
  rw [inv_mul_cancel_right] at he
  rw [he]

end LocalLieFamily
end Langlands.Endoscopy.Weighted
