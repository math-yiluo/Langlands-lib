import Langlands.Representation.RealReductive.VoganParabolicInflation
import Langlands.Representation.RealReductive.VoganDerivedAdjoint
import Langlands.Representation.RealReductive.VoganTransferDeterminant

/-! # Determinant twist and existence of standard induction -/

noncomputable section
open Langlands.RealReductive.VoganThetaParabolic
open private matrix_det_deriv from
  Langlands.Representation.RealReductive.VoganTransferDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z

namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
open FiniteVectors
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  (W : ModuleRep.{u,v,w} P) (D : ModuleRep.{u,v,z} P) [FiniteDimensional ℂ D.Space]

local notation "χ" => (LinearMap.det.comp D.groupAction)
def detDifferential : Module.Dual ℂ L := (LinearMap.trace ℂ D.Space).comp D.lieAction.toLinearMap

theorem continuous_det : Continuous (χ) := by
  let b := Module.finBasis ℂ D.Space
  change Continuous (fun k => LinearMap.det (D.groupAction k))
  simp_rw [← LinearMap.det_toMatrix b]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp_rw [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
  exact D.isGKModule.2.1 (b j) (b.coord i)

theorem hasDerivAt_det (γ : ℝ → K) (X : L) (h : P.IsTangent γ X) (h0 : γ 0 = 1) :
    HasDerivAt (fun t => (χ) (γ t)) (D.detDifferential X) 0 := by
  let b := Module.finBasis ℂ D.Space
  change HasDerivAt (fun t => LinearMap.det (D.groupAction (γ t)))
    (LinearMap.trace ℂ D.Space (D.lieAction X)) 0
  simp_rw [← LinearMap.det_toMatrix b,LinearMap.trace_eq_matrix_trace ℂ b]
  refine matrix_det_deriv _ _ (by simp [h0]) fun i j => ?_
  simp_rw [LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
  exact D.isGKModule.2.2.1 γ X h (b j) (b.coord i)

omit [FiniteDimensional ℂ D.Space] in
theorem trace_ad (k : K) (X : L) : D.detDifferential (P.ad k X) = D.detDifferential X := by
  have he : D.groupAction k * D.lieAction X = D.lieAction (P.ad k X) * D.groupAction k :=
    LinearMap.ext (D.isGKModule.2.2.2 k X)
  change LinearMap.trace ℂ D.Space (D.lieAction (P.ad k X)) =
    LinearMap.trace ℂ D.Space (D.lieAction X)
  calc
    _ = LinearMap.trace ℂ D.Space (D.groupAction k * D.lieAction X * D.groupAction k⁻¹) := by
      rw [he,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
    _ = _ := by rw [LinearMap.trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

def detGroup : Representation ℂ K W.Space where
  toFun k := (χ) k • W.groupAction k
  map_one' := by rw [map_one,map_one,one_smul]
  map_mul' k g := by
    rw [map_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

def detLie : L →ₗ⁅ℂ⁆ Module.End ℂ W.Space where
  toFun X := W.lieAction X + D.detDifferential X • (1 : Module.End ℂ W.Space)
  map_add' X Y := by rw [map_add,map_add,add_smul]; abel
  map_smul' c X := by rw [map_smul,map_smul,RingHom.id_apply,smul_add,smul_smul,smul_eq_mul]
  map_lie' {X Y} := by
    rw [LieHom.map_lie]
    have ht : D.detDifferential ⁅X,Y⁆ = 0 := by
      change LinearMap.trace ℂ D.Space (D.lieAction ⁅X,Y⁆) = 0
      rw [LieHom.map_lie,LinearMap.trace_lie]
    rw [ht,zero_smul,add_zero]
    simp only [LieRing.of_associative_ring_bracket,mul_add,add_mul,smul_mul_assoc,
      mul_smul_comm,mul_one,one_mul,smul_add,smul_smul]
    rw [mul_comm (D.detDifferential Y) (D.detDifferential X)]
    abel

/-- Twist `W` by the top exterior power of the finite-dimensional module `D`. -/
def detTwist (h0 : ∀ γ X, P.IsTangent γ X → γ 0 = 1) : ModuleRep.{u,v,w} P where
  Space := W.Space
  groupAction := W.detGroup D
  lieAction := W.detLie D
  isGKModule := by
    refine ⟨fun x => ?_,fun x l => ?_,fun γ X h x l => ?_,fun k X x => ?_⟩
    · have : Module.Finite ℂ (orbitSpan W.groupAction x) := W.isGKModule.1 x
      apply Submodule.finiteDimensional_of_le (S₂ := orbitSpan W.groupAction x)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k,rfl⟩
      exact Submodule.smul_mem _ ((χ) k) (action_mem_orbitSpan W.groupAction k x)
    · change Continuous fun k => l ((χ) k • W.groupAction k x)
      simp only [map_smul,smul_eq_mul]
      exact D.continuous_det.mul (W.isGKModule.2.1 x l)
    · change HasDerivAt (fun t => l ((χ) (γ t) • W.groupAction (γ t) x))
        (l (W.lieAction X x + D.detDifferential X • x)) 0
      have hh := (D.hasDerivAt_det γ X h (h0 γ X h)).mul (W.isGKModule.2.2.1 γ X h x l)
      simp only [map_smul,map_add,smul_eq_mul,h0 γ X h,map_one,Module.End.one_apply,
        one_mul,add_comm] at hh ⊢
      exact hh
    · change (χ) k • W.groupAction k (W.lieAction X x + D.detDifferential X • x) =
        W.lieAction (P.ad k X) ((χ) k • W.groupAction k x) +
          D.detDifferential (P.ad k X) • (χ) k • W.groupAction k x
      rw [map_add,map_smul,W.isGKModule.2.2.2,D.trace_ad,smul_add,map_smul,smul_comm (D.detDifferential X)]

end Langlands.Archimedean.HarishChandraPair.ModuleRep

namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

local instance : FiniteDimensional ℂ Q.nilModule.Space := by
  change FiniteDimensional ℂ Q.nilradical
  infer_instance

/-- The inflated module twisted by the determinant of the full nilradical. -/
def standardInput (W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair) :
    ModuleRep.{v,u,w} Q.parabolicPair :=
  (Q.inflate W).detTwist Q.nilModule fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun k : R.maximalCompact => (k : G)) h.1))

theorem isDeterminantTwist_standardInput (W : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair) :
    IsDeterminantTwist Q.projection Q.nilradical Q.ad_mem_nilradical Q.lie_mem_nilradical W
      (Q.standardInput W) := ⟨LinearEquiv.refl ℂ W.Space,fun _ _ => rfl,fun _ _ => rfl⟩

theorem exists_standardInduction (W : ModuleRep.{v,u,max u v w} Q.levi.group.harishChandraPair) :
    ∃ X : ModuleRep.{v,u,max u v w} R.harishChandraPair, Q.IsStandardInduction W X := by
  obtain ⟨X,hX⟩ := exists_cohomologicallyInducedFromTwist.{v,u,v,u,w,v,u}
    Q.coinductionMap_isGeometric Q.zuckermanMap_isGeometric Q.degree (Q.standardInput W)
  exact ⟨X,Q.standardInput W,Q.isDeterminantTwist_standardInput W,hX⟩

end Langlands.RealReductive.VoganThetaParabolic
