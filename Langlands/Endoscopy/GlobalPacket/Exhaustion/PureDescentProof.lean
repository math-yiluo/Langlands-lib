import Langlands.Endoscopy.GlobalPacket.Exhaustion.PureDescent
import Langlands.Stabilization.StandardModel.FibreDescentProof
import Langlands.Stabilization.StandardModel.FixedTorusProof
import Langlands.Stabilization.StandardModel.ParameterImageProof

/-! # Extending regular and based products before fibre descent -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.Stabilization.StandardModel
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.Stabilization.Coefficient FibreComparison
universe u v i

namespace PureDescent
variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F}
    {σ : HeckeData.Symmetries F Z.G} {W : Type u} [Group W] {L : MatrixLGroup W}
    {P : Type v} [Group P] {ψ : ParameterImage L P} {p : FinitePlace F}
    (X : ComponentForms ψ Z.D σ p) {J : Type i}
    [TopologicalSpace ↥(Z.D.awayTests σ (.inr p))] (a : J → Z.D.awayTests σ (.inr p))

private theorem extendProduct
    (hd : Dense (Submodule.span ℂ (Set.range a) : Set ↥(Z.D.awayTests σ (.inr p))))
    {A : Z.D.symmetric σ →ₗ[ℂ] ℂ} {l : Z.D.localTests σ (.inr p) →ₗ[ℂ] ℂ}
    {b : Z.D.awayTests σ (.inr p) →ₗ[ℂ] ℂ} (hb : Continuous b)
    (h : Product (Z := Z) X a A l b) :
    ∀ f g, A (Z.D.prodAt σ (.inr p) X.split f g) = l f * b g := by
  intro f g
  let insertAt : Z.D.awayTests σ (.inr p) →ₗ[ℂ] Z.D.symmetric σ :=
    { toFun := fun g => Z.D.prodAt σ (.inr p) X.split f g
      map_add' := by
        intro g g'
        apply Subtype.ext
        funext x
        simp [HeckeData.prodAt, HeckeData.multiplyAt, mul_add]
      map_smul' := by
        intro c g
        apply Subtype.ext
        funext x
        simp [HeckeData.prodAt, HeckeData.multiplyAt, smul_eq_mul, mul_left_comm] }
  have eq : Set.EqOn (A.comp insertAt) ⇑(l f • b) (Set.range a) := by
    rintro _ ⟨j, rfl⟩
    exact (h f).2 j
  have hc : Continuous ⇑(l f • b) := continuous_const.mul hb
  exact (LinearMap.eqOn_span' eq).closure (h f).1 hc (hd g)

end PureDescent

theorem pureDescent : PureDescentStatement.{u,v,i} := by
  intro F _ _ Z σ W _ L P _ ψ p X J _ a hd ho he T hreg hell hs
  apply fibreDescent.2 fixedTorus_translation parameterImage (Z := Z) X T hs
  · intro x
    refine ⟨(hreg x).1, fun h => ?_⟩
    obtain ⟨j, hj, A, hjA, hprod⟩ := (hreg x).2 h
    exact ⟨j, hj, A, hjA, PureDescent.extendProduct (Z := Z) X a hd (ho x) hprod⟩
  · intro x hx
    obtain ⟨B⟩ := hell x hx
    exact ⟨⟨B.base, B.s, B.component, B.normalizes, B.finiteOrder, B.based, B.b, B.iso,
      B.translated, B.levi, PureDescent.extendProduct (Z := Z) X a hd (he _) B.product⟩⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
