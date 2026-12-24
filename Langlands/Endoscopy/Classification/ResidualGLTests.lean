import Langlands.Endoscopy.Classification.ResidualConstantTerm
import Langlands.Representation.Character.WeightedTest

/-! # The general linear test space for an individual inducing block -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis ECR.Parabolic
open scoped Classical
universe u v w i g r o l

/-- Matrix coordinates and smoothness of the determinant twists used by the catalogue. -/
structure GLTestChart (D : ECR.Catalog.{u,v,w}) (b : Multiset D.Block)
    (X : Type g) [Group X] [TopologicalSpace X] where
  F : Type l
  [field : Field F]
  units : Fˣ ≃* D.U
  matrix : X ≃* Matrix.GeneralLinearGroup (Fin (D.dimension b)) F
  smooth : ∀ η : D.U →* ℂˣ, D.character η →
    IsLocallyConstant fun x => (η (units (matrix x).det) : ℂ)

namespace GLTestChart
attribute [instance] field
variable {D : ECR.Catalog.{u,v,w}} {b : Multiset D.Block}
    {X : Type g} [Group X] [TopologicalSpace X] (C : GLTestChart.{u,v,w,g,l} D b X)
    (θ : Distribution X)

/-- Test functions in matrix coordinates, evaluated by the given distribution. -/
def data : GeneralLinearData D b where
  K := C.F
  units := C.units
  test f := (fun x => f (C.matrix x)) ∈ schwartzBruhatSubmodule X
  theta f := θ ⟨_, f.property⟩
  twist η hη f hf := by
    let u : SchwartzBruhat X := ⟨_, hf⟩
    exact ⟨(C.smooth η hη).comp₂ u.locallyConstant (· * ·), u.hasCompactSupport.mul_left⟩

/-- Every test on the inducing group comes from a unique matrix test. -/
def tests : (C.data θ).Test ≃ SchwartzBruhat X where
  toFun f := ⟨fun x => f.val (C.matrix x), f.property⟩
  invFun f := ⟨fun m => f (C.matrix.symm m), by
    change (fun x => f (C.matrix.symm (C.matrix x))) ∈ schwartzBruhatSubmodule X
    simpa only [MulEquiv.symm_apply_apply] using f.property⟩
  left_inv f := Subtype.ext (funext fun m => congrArg f.val (C.matrix.apply_symm_apply m))
  right_inv f := Subtype.ext (funext fun x => congrArg f.val (C.matrix.symm_apply_apply x))

theorem character (f : (C.data θ).Test) : θ (C.tests θ f) = (C.data θ).theta f := rfl

/-- The determinant character on the group used for induction. -/
def detTwist (η : D.U →* ℂˣ) : X →* ℂˣ :=
  η.comp (C.units.toMonoidHom.comp (Matrix.GeneralLinearGroup.det.comp C.matrix.toMonoidHom))

theorem twisted (η : D.U →* ℂˣ) (hη : D.character η) (f : (C.data θ).Test) :
    (C.data θ).twisted η hη f =
      θ (Character.weightedTest (C.detTwist η) (C.smooth η hη) (C.tests θ f)) := rfl

end GLTestChart

namespace PacketTable.ProperInduction
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    (p : B.ProperInduction x) (T : B.GeneralLinear)

theorem single_dimension (ht : p.t = 1) (j : Fin p.t) :
    B.C.dimension p.glBlocks = B.C.dim (p.gl j) := by
  have e : Finset.univ = ({j} : Finset (Fin p.t)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  simp [glBlocks, ECR.Catalog.dimension, e]

/-- When there is one GL factor, evaluate at its unique index to transport
matrix coordinates and determinant twists to the entire GL product. -/
def singleChart (ht : p.t = 1) {F : Type l} [Field F] (uF : Fˣ ≃* B.C.U)
    (m : ∀ n, (T.group n).X ≃* Matrix.GeneralLinearGroup (Fin n) F)
    (hm : ∀ n (η : B.C.U →* ℂˣ), B.C.character η →
      IsLocallyConstant fun x => (η (uF (m n x).det) : ℂ)) :
    GLTestChart.{u,v,w,g,l} B.C p.glBlocks (p.GLProduct T) := by
  let j : Fin p.t := ⟨0, p.positive⟩
  letI : Unique (Fin p.t) := ⟨⟨j⟩, fun k => Fin.ext (by omega)⟩
  let a : p.GLProduct T ≃* (T.group (B.C.dim (p.gl j))).X :=
    MulEquiv.piUnique (fun k => (T.group (B.C.dim (p.gl k))).X)
  let aux (n : ℕ) (e : n = B.C.dim (p.gl j)) :
      {q : p.GLProduct T ≃* Matrix.GeneralLinearGroup (Fin n) F //
        ∀ η : B.C.U →* ℂˣ, B.C.character η →
          IsLocallyConstant fun y => (η (uF (q y).det) : ℂ)} := by
    subst n
    exact ⟨a.trans (m _), fun η hη => (hm _ η hη).comp_continuous (continuous_apply j)⟩
  exact { F := F, units := uF, matrix := (aux _ (p.single_dimension ht j)).val,
          smooth := (aux _ (p.single_dimension ht j)).property }

end PacketTable.ProperInduction
end Langlands.Endoscopy.Classification
