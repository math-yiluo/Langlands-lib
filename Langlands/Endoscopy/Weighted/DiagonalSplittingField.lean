import Langlands.Endoscopy.Weighted.DiagonalOpenKernel

/-! # A finite Galois field for the cover and toral action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.GenericLift
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 13000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [Algebra B.k L] [Algebra (B.twist.P.rationalPatch true) L]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (G : B.GenericLift F E L x)

/-- The intermediate field fixed by the joint kernel of the lattice and deck actions. -/
def splittingField : IntermediateField F L :=
  IntermediateField.fixedField (G.descent.action.ker ⊓ (B.twist.P.deckProj true F E L).ker)

theorem mem_splittingField (y : L) : y ∈ G.splittingField ↔
    ∀ τ : Gal(L/F), G.descent.action τ = 1 → B.twist.P.deckProj true F E L τ = 1 → τ y = y := by
  simp only [splittingField, IntermediateField.mem_fixedField_iff, Subgroup.mem_inf,
    MonoidHom.mem_ker, and_imp]

theorem cover_mem_splittingField (y : E) : algebraMap E L y ∈ G.splittingField :=
  (G.mem_splittingField _).mpr fun τ _ h => (B.twist.P.mem_ker_deckProj true F E L τ).mp h y

/-- The given embedding of the cover field, with codomain restricted. -/
def splitCover : E →ₐ[F] G.splittingField :=
  (IsScalarTower.toAlgHom F E L).codRestrict G.splittingField.toSubalgebra
    G.cover_mem_splittingField

theorem vector_mem_splittingField (χ : D.X) : G.vector χ ∈ G.splittingField := by
  refine (G.mem_splittingField _).mpr fun τ h _ => ?_
  rw [← G.descent.evaluate, h]
  rfl

/-- The regular toral vector over the joint splitting field. -/
def splitVector : ToralPoint D G.splittingField where
  toFun χ := ⟨G.vector χ, G.vector_mem_splittingField χ⟩
  map_add' χ ψ := Subtype.ext (map_add G.vector χ ψ)
  map_smul' c χ := Subtype.ext (map_smul G.vector c χ)

theorem splitVector_apply (χ : D.X) : (G.splitVector χ : L) = G.vector χ := rfl

theorem splitVector_regular : ToralRegular G.splitVector := by
  intro i h
  exact G.regular i (congrArg Subtype.val h)

variable [IsGalois F L]

instance splittingField_galois : IsGalois F G.splittingField := by
  unfold splittingField
  infer_instance

local instance (priority := high) splittingField_normal : Normal F G.splittingField :=
  G.splittingField_galois.to_normal

variable (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))

include hW in
theorem fixingSubgroup_splittingField : G.splittingField.fixingSubgroup =
    G.descent.action.ker ⊓ (B.twist.P.deckProj true F E L).ker := by
  have ho := (G.isOpen_ker hW).inter (B.twist.P.isOpen_ker_deckProj true F E L)
  let H := G.descent.action.ker ⊓ (B.twist.P.deckProj true F E L).ker
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩

include hW in
theorem splittingField_finite : FiniteDimensional F G.splittingField := by
  apply (InfiniteGalois.isOpen_iff_finite G.splittingField).mp
  rw [G.fixingSubgroup_splittingField hW]
  exact (G.isOpen_ker hW).inter (B.twist.P.isOpen_ker_deckProj true F E L)

include hW in
theorem restrict_ker_le : (AlgEquiv.restrictNormalHom G.splittingField :
    Gal(L/F) →* Gal(G.splittingField/F)).ker ≤ G.descent.action.ker := by
  rw [IntermediateField.restrictNormalHom_ker, G.fixingSubgroup_splittingField hW]
  exact inf_le_left

/-- The corrected action factored through the Galois group of the splitting field. -/
def splitAction : Gal(G.splittingField/F) →* (D.X ≃ₗ[ℤ] D.X) :=
  (AlgEquiv.restrictNormalHom G.splittingField : Gal(L/F) →* Gal(G.splittingField/F)).liftOfSurjective
    (AlgEquiv.restrictNormalHom_surjective L) ⟨G.descent.action, G.restrict_ker_le hW⟩

theorem splitAction_restrict (τ : Gal(L/F)) :
    G.splitAction hW (τ.restrictNormal G.splittingField) = G.descent.action τ := by
  change G.splitAction hW (AlgEquiv.restrictNormalHom G.splittingField τ) = _
  simp only [splitAction, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]

theorem splitAction_evaluate (τ : Gal(G.splittingField/F)) (χ : D.X) :
    G.splitVector (G.splitAction hW τ χ) = τ (G.splitVector χ) := by
  obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
  change G.splitVector (G.splitAction hW (γ.restrictNormal G.splittingField) χ) =
    γ.restrictNormal G.splittingField (G.splitVector χ)
  apply Subtype.ext
  rw [G.splitAction_restrict, G.splitVector_apply, AlgEquiv.restrictNormal_apply,
    G.splitVector_apply, G.descent.evaluate]

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.GenericLift
