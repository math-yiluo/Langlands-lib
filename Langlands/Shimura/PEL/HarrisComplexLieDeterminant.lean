import Langlands.Shimura.PEL.HarrisTaylorCMFullAlgebraDeterminant
import Langlands.Shimura.PEL.HarrisTaylorCMFieldLieCotangent
import Langlands.Shimura.PEL.HodgeDeterminantCharpoly
import Langlands.AbelianScheme.ComplexExponentialStatement

/-! # The normalized Harris determinant on the actual complex Lie sections -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField _root_.Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open Langlands.AbelianScheme Langlands.Scheme.Modules

variable {F A : Type} [Field F] [Algebra ℚ F] [Ring A] [Algebra ℚ A]

/-- The global sections of the complex point, identified with `ℂ` by the
affine global-sections isomorphism. -/
def complexSectionRingEquiv : Γ(ComplexBase, ⊤) ≃+* ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv

/-- The actual rational action on the complex Lie sections. -/
def complexFieldLieAction (p : ComplexBase ⟶ Spec (.of F))
    (X : AbelianScheme ComplexBase) (i : A →ₐ[ℚ] End0 X) :
    A →+* Module.End ℂ (FieldLie ℂ X) :=
  fieldLieAction p X i.toRingHom

set_option maxHeartbeats 800000 in
/-- Changing the actual scalar sections of the complex point to `ℂ` turns
the section determinant of a top Lie chart into the homogeneous determinant
of the complex Lie action. -/
theorem map_lieRationalSectionDeterminant_complex (p : ComplexBase ⟶ Spec (.of F))
    (X : AbelianScheme ComplexBase) (i : A →ₐ[ℚ] End0 X)
    {I : Type} [Fintype I]
    (e : SheafOfModules.free (R := ComplexBase.ringCatSheaf.over ⊤) I ≅ X.Lie.over ⊤)
    {ι : Type} [Fintype ι] (a : ι → A) :
    MvPolynomial.map complexSectionRingEquiv.toRingHom
        (lieRationalSectionDeterminant p X i.toRingHom e a
          (Over.mk (𝟙 (⊤ : ComplexBase.Opens)))) =
      HodgeDeterminant.rationalActionDeterminant (complexFieldLieAction p X i) a := by
  classical
  let v : Over (⊤ : ComplexBase.Opens) := Over.mk (𝟙 _)
  let : Module ℂ Γ(X.Lie, ⊤) := inferInstanceAs (Module ℂ (FieldLie ℂ X))
  let b : Module.Basis I Γ(ComplexBase, ⊤) Γ(X.Lie, ⊤) := localSectionBasis e v
  let σ : Γ(ComplexBase, ⊤) ≃+* ℂ := complexSectionRingEquiv
  have hσ (c : Γ(ComplexBase, ⊤)) (w : Γ(X.Lie, ⊤)) : σ c • w = c • w := by
    change σ.symm (σ c) • w = c • w
    rw [RingEquiv.symm_apply_apply]
  let bκ : Module.Basis I ℂ (FieldLie ℂ X) := b.mapCoeffs σ hσ
  have hentry (l : ι) (j k : I) :
      σ (LinearMap.toMatrix b b (lieRationalSectionOrderAction p X i.toRingHom v (a l)) j k) =
        LinearMap.toMatrix bκ bκ (complexFieldLieAction p X i (a l)) j k := by
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change σ (b.repr (lieRationalSectionOrderAction p X i.toRingHom v (a l) (b k)) j) =
      (b.mapCoeffs σ hσ).repr (fieldLieAction p X i.toRingHom (a l) ((b.mapCoeffs σ hσ) k)) j
    rw [Module.Basis.mapCoeffs_apply]
    rfl
  rw [lieRationalSectionDeterminant_eq_basis p X i.toRingHom e a v b]
  unfold HodgeDeterminant.rationalActionDeterminant
  rw [HodgeDeterminant.polynomial_basis_independent (Module.finBasis ℂ (FieldLie ℂ X)) bκ]
  exact HodgeDeterminant.map_polynomial_of_toMatrix σ.toRingHom b bκ _ _ hentry

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.AbelianScheme Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
open Langlands.Scheme.Modules Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "p" => Spec.map (CommRingCat.ofHom C.distinguishedEmbedding)
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] in
/-- The actual section map of the distinguished complex point, followed by the
identification of the complex sections with `ℂ`, is the distinguished embedding. -/
theorem complexSectionRingEquiv_secHom (x : F) :
    complexSectionRingEquiv ((secHom p ⊤).hom x) = C.distinguishedEmbedding x := by
  have hsection : secHom p ⊤ = CommRingCat.ofHom C.distinguishedEmbedding ≫
      (Scheme.ΓSpecIso (.of ℂ)).inv := by
    calc
      _ = (Scheme.ΓSpecIso (.of F)).inv ≫ (Spec.map (CommRingCat.ofHom
            C.distinguishedEmbedding)).appTop :=
        congrArg ((Scheme.ΓSpecIso (.of F)).inv ≫ ·)
          ((Spec.map (CommRingCat.ofHom C.distinguishedEmbedding)).appLE_eq_app (U := ⊤))
      _ = _ := (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom C.distinguishedEmbedding)).symm
  rw [hsection]
  exact complexSectionRingEquiv.apply_symm_apply _

/-- The normalized reflex determinant at the distinguished complex point
has the conjugated coefficients of the original Kottwitz determinant. -/
theorem map_harrisTaylorDeterminant_complex {ι : Type} [Fintype ι] (a : ι → A) :
    MvPolynomial.map complexSectionRingEquiv.toRingHom
      (MvPolynomial.map (secHom p ⊤).hom
        (D.kottwitzReflexDeterminantBaseChange C hΦ a (D.harrisTaylorReflexToCM C).toRingHom)) =
      MvPolynomial.map Complex.conjAe.toRingHom (D.kottwitzHodgeDeterminant C a) := by
  have hc : (complexSectionRingEquiv.toRingHom.comp (secHom p ⊤).hom).comp
      (D.harrisTaylorReflexToCM C).toRingHom =
        Complex.conjAe.toRingHom.comp (D.kottwitzCocharacterReflexField C).val.toRingHom := by
    apply RingHom.ext
    intro x
    change complexSectionRingEquiv ((secHom p ⊤).hom (D.harrisTaylorReflexToCM C x)) =
      Complex.conjAe (x : ℂ)
    rw [D.complexSectionRingEquiv_secHom C, D.distinguishedEmbedding_harrisTaylorReflexToCM C]
    rfl
  rw [MvPolynomial.map_map, D.map_kottwitzReflexDeterminantBaseChange C hΦ, hc,
    kottwitzReflexDeterminantBaseChange, ← D.map_kottwitzReflexDeterminant C hΦ a,
    MvPolynomial.map_map]

variable (X : AbelianScheme ComplexBase) (i : A →ₐ[ℚ] End0 X)

/-- Over the complex point, the full normalized Harris condition is the
comparison of the homogeneous determinants of the actual complex Lie action
with the conjugated Kottwitz determinants. -/
theorem harrisTaylorCMFullAlgebraLieDeterminantCondition_complex_iff :
    D.HarrisTaylorCMFullAlgebraLieDeterminantCondition C p X i ↔
    ∀ (ι : Type) [Fintype ι] (a : ι → A),
      HodgeDeterminant.rationalActionDeterminant (complexFieldLieAction p X i) a =
        MvPolynomial.map Complex.conjAe.toRingHom (D.kottwitzHodgeDeterminant C a) := by
  classical
  constructor
  · intro h ι _ a
    obtain ⟨I, _, ⟨e⟩⟩ := exists_fieldLieChart ℂ X
    have he := h ι a ⊤ I e (Over.mk (𝟙 _))
    unfold HarrisTaylorCMFullAlgebraLieDeterminantConditionAt at he
    rw [← map_lieRationalSectionDeterminant_complex p X i e a, he]
    exact D.map_harrisTaylorDeterminant_complex C a
  · intro h ι _ a U I _ e V
    apply D.harrisTaylorCMFullAlgebraLieDeterminantConditionAt_restrict C p X i e a
      (Over.homMk V.hom : V ⟶ Over.mk (𝟙 U))
    unfold HarrisTaylorCMFullAlgebraLieDeterminantConditionAt
    have hall (y z : ComplexBase) : y = z := Subsingleton.elim y z
    by_cases hU : U = ⊤
    · subst hU
      apply MvPolynomial.map_injective complexSectionRingEquiv.toRingHom
        complexSectionRingEquiv.injective
      rw [map_lieRationalSectionDeterminant_complex p X i e a]
      exact (h ι a).trans (D.map_harrisTaylorDeterminant_complex C a).symm
    · have hU' : U = ⊥ := by
        apply eq_bot_iff.mpr
        intro y hy
        exact (hU (top_unique fun z _ => by rw [← hall y z]; exact hy)).elim
      subst hU'
      apply MvPolynomial.ext
      intro d
      exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton Γ(ComplexBase, ⊥))) _ _

/-- The rational algebra acting on the original Kottwitz Hodge summand. -/
def harrisKottwitzRationalLieAction : A →+* Module.End ℂ (D.kottwitzHodgeModule C) :=
  (D.kottwitzHodgeAction C).toRingHom.comp
    (((Algebra.TensorProduct.includeRight :
      (ℝ ⊗[ℚ] A) →ₐ[ℝ] (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] A))).toRingHom).comp
      (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] (ℝ ⊗[ℚ] A)).toRingHom)

/-- In the Harris–Taylor normalization, the actual complex Lie
characteristic polynomials are the conjugate Kottwitz polynomials. -/
theorem harrisTaylorCMFullAlgebraLieDeterminantCondition_complex_charpoly_iff :
    D.HarrisTaylorCMFullAlgebraLieDeterminantCondition C p X i ↔
      ∀ a : A, (complexFieldLieAction p X i a).charpoly =
        (D.kottwitzHodgeCharpoly C a).map Complex.conjAe.toRingHom := by
  let : FiniteDimensional F A := D.finite
  let : FiniteDimensional ℚ A := FiniteDimensional.trans ℚ F A
  rw [D.harrisTaylorCMFullAlgebraLieDeterminantCondition_complex_iff C X i]
  let g : ℂ ≃+* ℂ := Complex.conjAe.toRingEquiv
  let ρ := complexFieldLieAction p X i
  let τ := D.harrisKottwitzRationalLieAction C
  constructor
  · intro h a
    exact HodgeDeterminant.charpoly_eq_map_of_rationalActionDeterminant g ρ τ
      (fun a => h (Fin 2) a) a
  · intro h ι _ a
    exact HodgeDeterminant.rationalActionDeterminant_eq_map_of_charpoly g ρ τ h a

end Langlands.Shimura.CentralSimpleUnitaryData
