import Langlands.BaseChange.TwistedLeviMackeyComposition
import Langlands.BaseChange.TwistedLeviMackeyDiagonal
import Langlands.BaseChange.TwistedLeviMackeyGeometricTrace
import Langlands.LocalField.FiniteExtensionModuleTopology

/-! # The Mackey relations from the associated-Levi trace equality -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory

universe u v z

section Relations

variable {F : Type u} [Field F] [TopologicalSpace F] {E : Type v} [Field E] [Algebra F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E]
  [IsModuleTopology F E] {n : ℕ} {B : BlockShape n}
  [∀ D : BlockShape n, MeasurableSpace (D.Levi E)]
  [∀ D : BlockShape n, BorelSpace (D.Levi E)]
  [∀ D : BlockShape n, T2Space (D.Levi E)]
  [∀ D : BlockShape n, LocallyCompactSpace (D.Levi E)]
  [∀ D : BlockShape n, TotallyDisconnectedSpace (D.Levi E)]
  (σ : E ≃ₐ[F] E) (μs : ∀ D : BlockShape n, Measure (D.Levi E))
  [∀ D, (μs D).IsHaarMeasure]
  {CT : ∀ C : ProperRefinement E B,
    SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.1.Levi E)}
  {L : ∀ C : ProperRefinement E B,
    SchwartzBruhat (C.1.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)}
  (hCT : ∀ C, IsLeviInductionTransfer.{u, v, z} σ B (μs B) C.1 (μs C.1) (CT C))
  (hL : ∀ C : ProperRefinement E B,
    IsLeviJacquetTransfer.{u, v, z} σ C.2.1 (μs B) (μs C.1) (L C))

include hCT hL

/-- The Mackey relations follow from geometric expansions of every descent operator on
the induced traces of the coefficient universe and of the relative induced function
model. -/
theorem hasLeviJacquetMackeyRelations_of_geometricExpansions
    (hGeo : ∀ C D : ProperRefinement E B, ∃ (b : ℕ) (R : Fin b → BlockRefinement D.1),
      HasLeviDescentGeometricExpansion.{u, v, z} σ (μs B) C D (L C ∘ₗ CT C) R)
    (hGeo' : ∀ C D : ProperRefinement E B, ∃ (b : ℕ) (R : Fin b → BlockRefinement D.1),
      HasLeviDescentGeometricExpansion.{u, v, max v z} σ (μs B) C D (L C ∘ₗ CT C) R) :
    HasLeviJacquetMackeyRelations.{u, v, z} σ B (μs B) CT L := by
  classical
  let U := leviProperInducedSpan.{u, v, z} σ B (μs B)
  have hEnd (C : ProperRefinement E B) : ∃ T : Module.End ℂ U, ∀ d : U,
      (T d : Distribution (B.Levi E)) = (d : Distribution (B.Levi E)) ∘ₗ (L C ∘ₗ CT C) ∧
      T d ∈ leviInducedPiece.{u, v, z} σ B (μs B) C :=
    exists_leviDescentEnd.{u, v, z} σ (μs B) C (μs C.1) (hCT C) (hL C)
  choose T hT using hEnd
  choose b R hR using hGeo
  choose b' R' hR' using hGeo'
  have hTc (C : ProperRefinement E B) (y : U) :
      (T C y : Distribution (B.Levi E)) = (y : Distribution (B.Levi E)) ∘ₗ (L C ∘ₗ CT C) :=
    (hT C y).1
  refine ⟨T, fun C D => leviDescentMultiplicity D (R C D), hTc, fun C => ?_,
    fun C D x hx => ?_, fun C D => ?_⟩
  · exact leviDescentMultiplicity_ne_zero σ μs (hR C C)
  · exact leviDescent_sub_multiplicity_mem_filtration σ μs hCT C D (L C ∘ₗ CT C) (hR C D)
      (T C) (hTc C) x hx
  · exact leviDescent_mul_mem_span σ μs hCT hL C D (hR' C D) T hTc

end Relations

/-- The Mackey relations on the proper induced span, assuming the twisted trace equality
for normalized induction from Weyl-associated refinements at the coefficient universe and
at the universe of the relative induced function model. -/
theorem twistedLeviJacquetMackey_of_associatedInduction
    (hAssoc : TwistedLeviAssociatedInductionStatement.{u, v, z})
    (hAssoc' : TwistedLeviAssociatedInductionStatement.{u, v, max v z}) :
    TwistedLeviJacquetMackeyStatement.{u, v, z} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE μs hμ B CT L hCT hL
  let : Module.Finite F E := hE.1
  let iM : ∀ C : BlockShape n, MeasurableSpace (C.Levi E) := fun _ => borel _
  have iB : ∀ C : BlockShape n, BorelSpace (C.Levi E) := fun _ => ⟨rfl⟩
  have iT : ∀ C : BlockShape n, T2Space (C.Levi E) := fun C => levi_t2Space_of_finite F E C
  have iL : ∀ C : BlockShape n, LocallyCompactSpace (C.Levi E) := fun C =>
    levi_locallyCompactSpace_of_finite F E C
  have iD : ∀ C : BlockShape n, TotallyDisconnectedSpace (C.Levi E) := fun C =>
    levi_totallyDisconnectedSpace_of_finite F E C
  let := LocalField.FiniteExtension.valuativeRel F E
  let := LocalField.FiniteExtension.isLocalField_of_isModuleTopology F E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let T := CharZeroLocalField.topologicalData E
  let : Algebra F (CharZeroLocalField.padicField E).Carrier := ‹Algebra F E›
  refine hasLeviJacquetMackeyRelations_of_geometricExpansions σ μs hCT hL
    (fun C D => ?_) (fun C D => ?_)
  · exact @exists_leviDescent_geometricTraceSum.{u, v, z, z}
      F _ _ _ _ _ (CharZeroLocalField.residueChar E) _ (CharZeroLocalField.padicField E) _
      T hAssoc (inferInstanceAs (IsModuleTopology F E)) σ l n hE iM iB iT iL iD μs hμ
      B C D (CT C) (L C) (hCT C) (hL C)
  · exact @exists_leviDescent_geometricTraceSum.{u, v, z, max v z}
      F _ _ _ _ _ (CharZeroLocalField.residueChar E) _ (CharZeroLocalField.padicField E) _
      T hAssoc' (inferInstanceAs (IsModuleTopology F E)) σ l n hE iM iB iT iL iD μs hμ
      B C D (CT C) (L C) (hCT C) (hL C)

end Langlands.BaseChange.TwistedLeviPaleyWiener
