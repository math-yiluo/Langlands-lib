import Langlands.Shimura.PEL.HarrisTaylorCMFieldLieCotangent
import Langlands.Shimura.PEL.HarrisTaylorCMCotangentTrace

/-! # Rank of the Rosati-symmetric cotangent quotient at a Harris field point -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField _root_.Algebra Module
open Langlands.AbelianScheme Langlands.Scheme.Modules
open Langlands.Algebra.RosatiSymmetric Langlands.Global.CMRealization
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

section CovectorAction

variable {κ F A : Type} [Field κ] [Field F] [NumberField F] [Ring A] [Algebra ℚ A]
  (β : Spec (.of κ) ⟶ Spec (.of F)) (B : AbelianScheme (Spec (.of κ)))
  (i : A →ₐ[ℚ] End0 B)

/-- Pullback of Lie covectors is an action of the opposite algebra. -/
private def covectorRingAction : Aᵐᵒᵖ →+* Module.End κ (Module.Dual κ (FieldLie κ B)) where
  toFun a := cmLieCovectorAction β B i a.unop
  map_zero' := by
    ext l x
    change l (fieldLieAction β B i.toRingHom 0 x) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]
  map_one' := by
    ext l x
    change l (fieldLieAction β B i.toRingHom 1 x) = l x
    rw [map_one, Module.End.one_apply]
  map_add' a b := by
    ext l x
    change l (fieldLieAction β B i.toRingHom (a.unop + b.unop) x) =
      l (fieldLieAction β B i.toRingHom a.unop x) + l (fieldLieAction β B i.toRingHom b.unop x)
    rw [map_add, LinearMap.add_apply, map_add]
  map_mul' a b := by
    ext l x
    change l (fieldLieAction β B i.toRingHom (b.unop * a.unop) x) =
      l (fieldLieAction β B i.toRingHom b.unop (fieldLieAction β B i.toRingHom a.unop x))
    rw [map_mul, Module.End.mul_apply]

end CovectorAction

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

private theorem fieldLie_centralTrace [IsCMField F] {κ : Type} [Field κ]
    (f : CommRingCat.of F ⟶ CommRingCat.of κ) (B : AbelianScheme (Spec (.of κ)))
    (i : A →ₐ[ℚ] End0 B)
    (h : D.HarrisTaylorCMRationalLieDeterminantCondition C (Spec.map f) B i) (a : F) :
    LinearMap.trace κ (FieldLie κ B)
      (fieldLieAction (Spec.map f) B i.toRingHom (algebraMap F A a)) =
      f (HarrisTaylor.lieTraceValue L F n a) := by
  classical
  let S := Spec (CommRingCat.of κ)
  let p : S ⟶ Spec (.of F) := Spec.map f
  obtain ⟨J, _, ⟨e⟩⟩ := exists_fieldLieChart κ B
  let v : Over (⊤ : S.Opens) := Over.mk (𝟙 _)
  let : Module κ Γ(B.Lie, ⊤) := inferInstanceAs (Module κ (FieldLie κ B))
  let b : Module.Basis J Γ(S, ⊤) Γ(B.Lie, ⊤) := localSectionBasis e v
  let σ : Γ(S, ⊤) ≃+* κ := (Scheme.ΓSpecIso (.of κ)).commRingCatIsoToRingEquiv
  have hσ (c : Γ(S, ⊤)) (w : Γ(B.Lie, ⊤)) : σ c • w = c • w := by
    change σ.symm (σ c) • w = c • w
    rw [RingEquiv.symm_apply_apply]
  let bκ : Module.Basis J κ (FieldLie κ B) := b.mapCoeffs σ hσ
  let g := fieldLieAction p B i.toRingHom (algebraMap F A a)
  let g₀ := lieRationalSectionOrderAction p B (HarrisTaylor.centralAction B i) v a
  have htrace : LinearMap.trace κ (FieldLie κ B) g =
      σ (LinearMap.trace Γ(S, ⊤) Γ(B.Lie, ⊤) g₀) := by
    rw [LinearMap.trace_eq_matrix_trace κ bκ, LinearMap.trace_eq_matrix_trace _ b,
      AddMonoidHom.map_trace]
    congr 1
    ext j k
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
    change (b.mapCoeffs σ hσ).repr (g ((b.mapCoeffs σ hσ) k)) j =
      σ (b.repr (g₀ (b k)) j)
    rw [Module.Basis.mapCoeffs_apply]
    rfl
  have hcentral := D.harrisTaylorCMRationalLieDeterminantCondition_centralTrace C p B i h
    ⊤ J e a v
  unfold HarrisTaylor.CentralLieTraceConditionAt at hcentral
  rw [lieRationalSectionTrace_eq_trace] at hcentral
  have hsection : secHom p ⊤ = f ≫ (Scheme.ΓSpecIso (.of κ)).inv := by
    calc
      _ = (Scheme.ΓSpecIso (.of F)).inv ≫ (Spec.map f).appTop :=
        congrArg ((Scheme.ΓSpecIso (.of F)).inv ≫ ·) ((Spec.map f).appLE_eq_app (U := ⊤))
      _ = _ := (Scheme.ΓSpecIso_inv_naturality f).symm
  change LinearMap.trace κ (FieldLie κ B) g = _
  rw [htrace, show LinearMap.trace Γ(S, ⊤) Γ(B.Lie, ⊤) g₀ = _ from hcentral]
  change σ (secHom p ⊤ (HarrisTaylor.lieTraceValue L F n a)) = _
  rw [hsection]
  exact σ.apply_symm_apply _

/-- The actual normalized Lie covectors give a Rosati-symmetric quotient of rank `n - 1`. -/
theorem cmFieldLieCotangentRank : CMFieldLieCotangentRankStatement D C := by
  intro κ _ β B i h
  let : IsCMField F := IsCMField.ofCMExtension E F
  obtain ⟨f, rfl⟩ := Spec.map_surjective β
  let : Algebra F κ := f.hom.toAlgebra
  let : Algebra L κ := _root_.Algebra.compHom κ (algebraMap L F)
  let : CharZero κ := (RingHom.charZero_iff f.hom.injective).mp inferInstance
  let : IsScalarTower L F κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower ℚ F κ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsScalarTower ℚ L κ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : Module.Finite F A := D.finite
  let : _root_.Algebra.IsCentral F A := D.central
  let : IsSimpleRing A := D.simple
  let : StarRing A := HarrisPolarizedWeilLevel.auxiliaryStarRing D C
  let : Module.Finite κ (Module.Dual κ (FieldLie κ B)) :=
    Module.Finite.of_basis (finBasis κ (FieldLie κ B)).dualBasis
  let ρ := covectorRingAction (Spec.map f) B i
  have hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  have hA : finrank F Aᵐᵒᵖ = n * n := by
    rw [← (MulOpposite.opLinearEquiv F : A ≃ₗ[F] Aᵐᵒᵖ).finrank_eq, D.dimension, pow_two]
  have hstar (a : F) : star (algebraMap F Aᵐᵒᵖ a) = algebraMap F Aᵐᵒᵖ (conjQ F a) := by
    apply MulOpposite.unop_injective
    change (D.harrisHodgePELAlgebra C).involution (algebraMap F A a) =
      algebraMap F A (conjQ F a)
    exact (D.harrisHodgePELAlgebra C).onCenter a
  have htrace (a : F) :
      LinearMap.trace κ (Module.Dual κ (FieldLie κ B)) (ρ (algebraMap F Aᵐᵒᵖ a)) =
        algebraMap F κ (HarrisTaylor.lieTraceValue L F n a) := by
    change LinearMap.trace κ _
        (Module.Dual.transpose (fieldLieAction (Spec.map f) B i.toRingHom (algebraMap F A a))) = _
    rw [LinearMap.trace_transpose']
    exact fieldLie_centralTrace D C f B i h.1 a
  have hrank := HarrisTaylor.finrank_cotangent_of_harris_trace ρ hn hA hstar htrace
  have hrel : relations (cmLieCovectorAction (Spec.map f) B i) = relations (⇑ρ) := by
    unfold relations
    congr 2
    ext z
    constructor
    · rintro ⟨a, x, y, rfl⟩
      exact ⟨MulOpposite.op a, x, y, rfl⟩
    · rintro ⟨a, x, y, rfl⟩
      exact ⟨a.unop, x, y, rfl⟩
  change finrank κ (Cotangent (cmLieCovectorAction (Spec.map f) B i)) = n - 1
  exact (Submodule.quotEquivOfEq _ _ hrel).finrank_eq.trans hrank

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
