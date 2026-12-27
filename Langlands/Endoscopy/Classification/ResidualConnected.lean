import Langlands.Endoscopy.Classification.ResidualPositiveTrace

/-! # Connected positive constant terms and the twisted contraction -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.ProperInduction.MatrixChart
open HarmonicAnalysis Packet Packet.BlockProjection Transfers ECR.Parabolic CoTempered.OrderedResidual
open scoped Classical
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {p : B.ProperInduction x} {T : B.GeneralLinear}
    {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    (C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)
    (D : B.Transfers.{u,v,w,i,g,max g r,o,a}) (s : A (B.P p.residual).I)

abbrev upperGroup := B.Y.group (upperSide D s).factor.param.group
abbrev lowerGroup := B.Y.group (lowerSide D s).factor.param.group
abbrev positiveSheets := (PrincipalFactors.index D x p.residual (pad p.keep s) s : ℂ)

/-- Weight the GL variable in the constant term by the positive twisting character. -/
def weightTest : SchwartzBruhat (p.GLProduct T) →ₗ[ℂ] SchwartzBruhat (p.GLProduct T) where
  toFun := Character.weightedTest (C.gl.detTwist (upperSide D s).factor.eta)
    (C.gl.smooth _ (upperSide D s).factor.isCharacter)
  map_add' := by
    intro f g
    ext z
    exact mul_add _ _ _
  map_smul' := by
    intro c f
    ext z
    exact mul_left_comm _ _ _

theorem positiveChar_eq : C.positiveChar D s = C.theta.comp (C.weightTest D s) := by
  apply LinearMap.ext
  intro f
  obtain ⟨t,rfl⟩ := (C.gl.tests C.theta).surjective f
  exact C.positive_weight D s t

variable [NonarchimedeanGroup (upperGroup D s).X]

/-- An ordinary parabolic on the actual upper positive group with the same
GL coordinates and measure as in the ambient matrix chart. -/
structure PositiveParabolic where
  model : ParabolicModel (upperGroup D s).X (p.GLProduct T × (lowerGroup D s).X)
  coords : model.Coordinates (C.dg.prod (lowerGroup D s).haar)
  components : coords.Components

namespace PositiveParabolic
variable {C D s} [SecondCountableTopology (upperGroup D s).X] (A : C.PositiveParabolic D s)

/-- Sample the normalized constant term on the GL product. Every residual
slice is supported in the identity component. -/
def expansion (h : B.S.ConnectedTest (upperSide D s).factor.param.group) :
    Expansion C.data (B.S.ConnectedTest (lowerSide D s).factor.param.group) where
  n := (A.coords.slices (C.gl.tests C.theta) h.val).n
  gl := (A.coords.slices (C.gl.tests C.theta) h.val).gl
  rest j := ⟨(A.coords.slices (C.gl.tests C.theta) h.val).rest j,by
    intro z hz
    exact A.coords.slices_component _ A.components h.val j z
      (fun y e => h.property y (fun hy => hz (e.mp hy)))⟩

theorem expands (h : B.S.ConnectedTest (upperSide D s).factor.param.group) :
    A.coords.constant h.val = ∑ j, SchwartzBruhat.tensor
      (C.gl.tests C.theta ((A.expansion h).gl j)) ((A.expansion h).rest j).val := by
  ext y
  rw [Submodule.coe_sum, Finset.sum_apply]
  exact A.coords.slices_expand (C.gl.tests C.theta) h.val y

def factors
    (posEta : (upperSide D s).factor.eta = (lowerSide D s).factor.eta)
    (negEta : (D.choice x (pad p.keep s)).neg.factor.eta = (D.choice p.residual s).neg.factor.eta)
    (posIndex : B.C.kind (lowerSide D s).factor.param.group = .evenO →
      B.C.kind (upperSide D s).factor.param.group = .evenO)
    (same : (D.choice p.residual s).neg.key = (D.choice x (pad p.keep s)).neg.key)
    (pos : D.ECR1 (upperSide D s).key) (pos₀ : D.ECR1 (lowerSide D s).key)
    (neg : D.ECR1 (D.choice x (pad p.keep s)).neg.key) :
    D.PrincipalFactors C.data x p.residual (pad p.keep s) s :=
  ⟨posEta,negEta,posIndex,same,pos,pos₀,neg,A.expansion⟩

variable (F : D.PrincipalFactors C.data x p.residual (pad p.keep s) s)

theorem constant (hc : F.ct = A.expansion)
    (h : B.S.ConnectedTest (upperSide D s).factor.param.group) :
    A.coords.constant h.val = ∑ j, SchwartzBruhat.tensor
      (C.gl.tests C.theta ((F.ct h).gl j)) ((F.ct h).rest j).val := by
  rw [hc, A.expands]

/-- The contracted positive test, including the component index. -/
theorem send (hc : F.ct = A.expansion) (h : (D.E x (pad p.keep s)).Tests) :
    (F.send h).1.val = (positiveSheets D s)⁻¹ •
      A.coords.descend (C.positiveChar D s) h.1.val := by
  change _ = (positiveSheets D s)⁻¹ • Distribution.partialApplyFst (C.positiveChar D s)
    (A.coords.constant h.1.val)
  erw [A.constant F hc h.1]
  simp only [map_sum,Distribution.partialApplyFst_tensor,positive_weight]
  rfl

/-- Evaluate a product orbital term directly on the positive constant term. -/
theorem pair (hc : F.ct = A.expansion)
    (Z : D.OrderedCuts p.residual s) (h : (D.E x (pad p.keep s)).Tests)
    (δ : Z.groupOrbits.Regular) (Ω : Distribution (p.GLProduct T)) :
    pairValue F Z h δ Ω = (positiveSheets D s)⁻¹ *
      Distribution.tensor (Ω.comp (C.weightTest D s))
        ((target Z δ).comp (SchwartzBruhat.tensorBilinear.flip (F.send h).2.val))
        (A.coords.constant h.1.val) := by
  erw [A.constant F hc h.1, map_sum]
  apply congrArg ((positiveSheets D s)⁻¹ * ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (Distribution.tensor_apply_tensor (Ω.comp (C.weightTest D s))
    ((target Z δ).comp (SchwartzBruhat.tensorBilinear.flip (F.send h).2.val))
    (C.gl.tests C.theta ((F.ct h.1).gl j)) ((F.ct h.1).rest j).val).symm

end PositiveParabolic
end Langlands.Endoscopy.Classification.PacketTable.ProperInduction.MatrixChart
