import Langlands.Endoscopy.CoTempered.InitialPrefix
import Langlands.Representation.Induction.BinaryProductTensor

/-! # Individual normalized terms with a full first factor -/

namespace Langlands.Endoscopy.CoTempered
open Induction Induction.BinaryTensor Aubert.General InitialPrefix
open _root_.CategoryTheory
open scoped TensorProduct
universe g r
set_option maxHeartbeats 1400000

/-- In product coordinates, a radical contained in the residual factor gives
an isomorphism of normalized terms with a formula on representatives. -/
def InitialComponentTermsStatement : Prop :=
  ∀ {X G H : Type g} [Group X] [Group G] [Group H]
    [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace H]
    [NonarchimedeanGroup X] [NonarchimedeanGroup G] [NonarchimedeanGroup H]
    [LocallyCompactSpace X] [LocallyCompactSpace G] [LocallyCompactSpace H]
    {P M V : Subgroup X} {Q N U : Subgroup H} [CompactSpace (LeftQuotient Q)]
    (d : IsSemidirectDecomposition P M V) (d' : IsSemidirectDecomposition Q N U)
    (dv : IsClosed (V : Set X)) (du : IsClosed (U : Set H)),
    IsUnimodularModulus V dv → IsUnimodularModulus U du →
    ∀ e : X ≃ₜ* G × H, (∀ x, x ∈ P ↔ (e x).2 ∈ Q) →
    (∀ x, x ∈ V ↔ (e x).1 = 1 ∧ (e x).2 ∈ U) →
    ∀ (A : SmoothRep.{0,g,max g r} ℂ G) (B : SmoothRep.{0,g,max g r} ℂ H)
      (C : SmoothRep.{0,g,max g r} ℂ X) (i : (pack e A).obj B ≅ C),
    let σ := inducingRepresentation d dv ((jacquetFunctor d dv).obj C)
    let τ := inducingRepresentation d' du ((jacquetFunctor d' du).obj B)
    ∃ F : Representation.Equiv ((external A.representation (smoothInduced Q τ)).comp e.toMonoidHom)
        (smoothInduced P σ),
      ∀ (a : A) (v : SmoothFunctions Q τ) (x : X) (b : B),
        eval Q τ v (e x).2 = Jacquet.Localization.mk B.representation U 1 b →
        eval P σ (F (a ⊗ₜ[ℂ] v)) x = Jacquet.Localization.mk C.representation V 1
          (SmoothRep.hom i.hom (A.representation (e x).1 a ⊗ₜ[ℂ] b))

end Langlands.Endoscopy.CoTempered
