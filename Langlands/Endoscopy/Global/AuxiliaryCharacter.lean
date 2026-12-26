import Langlands.Endoscopy.Global.AuxiliaryForget
import Langlands.Endoscopy.Global.AuxiliaryChange
import Langlands.Endoscopy.Global.KernelTrivialProof
import Langlands.Endoscopy.Global.CanonicalExtensionProof
import Langlands.Endoscopy.TorusLLC.Basic
import Langlands.ClassFieldTheory.Global.AbsoluteWeilGroupStatement
import Langlands.ClassFieldTheory.Global.RelativeWeilTransferReciprocityProof
import Langlands.Global.NumberFieldAdeleTensorComparison

/-! # The global Weil group and the character attached to auxiliary data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.CompletionPadic Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.ClassFieldTheory.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

/-- Identify the ambient global group with the absolute Weil group of the arithmetic
fundamental classes. At finite places the specified localizations are local Weil maps. -/
structure Setting.WeilModel (S : Setting F) where
  classes : FundamentalClass.ClassFamily.{0}
  arithmetic : RelativeWeilGroup.IsArithmeticClassFamily classes
  restriction : FundamentalClass.Restriction classes
  system : WeilMapSystem classes F (AlgebraicClosure F) restriction
  surjective : ∀ K, Function.Surjective (system.toLevel K)
  identify : S.W ≃ₜ* system.WeilGroup
  lies_over : ∀ w, system.toGalois (identify w) = S.projection w
  finite : ∀ v : FinitePlace F,
    ∃ e : Langlands.Weil.Local.localWeilGroup (padicField v) ≃ₜ* S.Wv (.inr v),
      (∀ w, S.localProjection (.inr v) (e w) = Langlands.Weil.Local.localProjection (padicField v) w) ∧
      system.IsLocalWeilMap v ((ContinuousMonoidHom.toContinuousMonoidHom identify).comp
        ((S.localization (.inr v)).comp (ContinuousMonoidHom.toContinuousMonoidHom e)))

namespace Setting.WeilModel

variable {S : Setting F} (M : S.WeilModel)

/-- The adelic points of the induced torus of a finite subextension are its ideles. -/
def inducedPoints (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E] :
    letI : NumberField E := NumberField.of_module_finite F E
    AdelicGroupPoints F (TorusLLC.inducedTorus E).toGrp ≃* Ideles E :=
  letI : NumberField E := NumberField.of_module_finite F E
  (Corepresented.affinePointsEquiv (WeilGm.functor (CommRingCat.of F) E)
    (WeilGm.corepresentableBy (CommRingCat.of F) E) (CommAlgCat.of F (Adeles F))).trans
      (Units.mapEquiv (numberFieldAdeleTensorEquiv F E).toMulEquiv)

/-- The image in the idele class group of `E` of a Weil element over `E`.
At a finite Galois layer `K` containing `E`, use transfer from the relative Weil
group of `K/E` on the preimage of the element at that layer. -/
def Represents (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (w : S.W) (x : AdelicGroupPoints F (TorusLLC.inducedTorus E).toGrp) : Prop :=
  letI : NumberField E := NumberField.of_module_finite F E
  ∃ (K : FiniteGaloisIntermediateField F (AlgebraicClosure F)) (h : E ≤ K.toIntermediateField),
    letI : Algebra E K := (IntermediateField.inclusion h).toAlgebra
    letI : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq (congrFun rfl)
    letI : IsGalois E K := IsGalois.tower_top_of_isGalois F E K
    ∃ u : RelativeWeilGroup M.classes E K,
      RelativeWeilGroup.restrictionInclusion M.classes F K E M.restriction u =
        M.system.toLevel K (M.identify w) ∧
      RelativeWeilGroup.transfer M.classes E K u = ideleClassMap E (inducedPoints E x)

/-- Every idele is represented. Use the normal closure as a finite layer,
relative reciprocity over `E`, and surjectivity of the layer projection. -/
theorem exists_represents (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (x : AdelicGroupPoints F (TorusLLC.inducedTorus E).toGrp) : ∃ w, M.Represents E w x := by
  let K : FiniteGaloisIntermediateField F (AlgebraicClosure F) :=
    { toIntermediateField := IntermediateField.normalClosure F E (AlgebraicClosure F)
      finiteDimensional := normalClosure.is_finiteDimensional F E (AlgebraicClosure F)
      isGalois := IsGalois.normalClosure F E (AlgebraicClosure F) }
  have h : E ≤ K.toIntermediateField := IntermediateField.le_normalClosure E
  let : NumberField K := FiniteGaloisLayer.numberField K
  let : NumberField E := NumberField.of_module_finite F E
  let : Algebra E K := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  let : IsGalois E K := IsGalois.tower_top_of_isGalois F E K
  obtain ⟨I, hI, hc⟩ := M.arithmetic
  obtain ⟨u, hu⟩ := (RelativeWeilGroup.relativeWeilTransferReciprocity I hI M.classes hc E K).1
    (ideleClassMap E (inducedPoints E x))
  obtain ⟨w, hw⟩ := M.surjective K
    (RelativeWeilGroup.restrictionInclusion M.classes F K E M.restriction u)
  obtain ⟨w, rfl⟩ := M.identify.surjective w
  exact ⟨w, K, h, u, hw.symm, hu⟩

/-- Multiplicativity and the induced-torus normalization of the torus correspondence.
The convention evaluates the parameter directly on a Weil element representing the idele. -/
structure Normalized (pair : GlobalTorusPairingFamily F S.W) : Prop
    extends IsGlobalTorusCorrespondence S.projection.toMonoidHom pair where
  mul : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ∀ (a b : S.W → DualTorus F T),
    IsContinuousDualCocycle F S.projection.toMonoidHom T a →
    IsContinuousDualCocycle F S.projection.toMonoidHom T b →
    ∀ x, pair T (a * b) x = pair T a x * pair T b x
  induced : ∀ (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (a : S.W → DualTorus F (TorusLLC.inducedTorus E)),
    IsContinuousDualCocycle F S.projection.toMonoidHom (TorusLLC.inducedTorus E) a →
    ∀ w x, M.Represents E w x → pair (TorusLLC.inducedTorus E) a x =
      a w (Multiplicative.ofAdd (TorusLLC.identityCocharacter E))

end Setting.WeilModel

namespace Realization.QuasiSplitAuxiliary

variable {S : Setting F} {D : S.Datum} {R : Realization D}

/-- Auxiliary data including the dual projection and the identification of the
stored character with the character of the projected parameter. -/
structure Attached (pair : GlobalTorusPairingFamily F S.W) (A : R.QuasiSplitAuxiliary) where
  proj : A.toAuxiliary.KernelProjection
  parameter : S.W → DualTorus F A.toAuxiliary.Kernel
  factors : A.toAuxiliary.IsKernelParameter proj parameter
  character : ∀ z, A.kernelCharacter.character z = pair A.toAuxiliary.Kernel parameter z

variable {pair : GlobalTorusPairingFamily F S.W} {A : R.QuasiSplitAuxiliary}

theorem Attached.canonical (P : Attached pair A) :
    A.toAuxiliary.IsCanonicalCharacter pair P.proj A.kernelCharacter :=
  ⟨P.parameter, P.factors, P.character⟩

theorem Attached.cocycle (P : Attached pair A) :
    IsContinuousDualCocycle F S.projection.toMonoidHom A.toAuxiliary.Kernel P.parameter :=
  P.factors.isContinuousDualCocycle

/-- Given the natural projection, install the attached character in existing
auxiliary data without changing any local, geometric or L-group data. -/
theorem exists_attached (A : R.QuasiSplitAuxiliary) (P : A.toAuxiliary.KernelProjection)
    {M : S.WeilModel} (h : M.Normalized pair) :
    ∃ χ : A.extension.globalKernel.Character,
      Nonempty (Attached pair { A with kernelCharacter := χ }) := by
  obtain ⟨χ, c, hc, hχ⟩ := A.toAuxiliary.exists_canonicalCharacter
    Realization.Auxiliary.kernelTrivial h.toIsGlobalTorusCorrespondence P
  exact ⟨χ, ⟨P, c, hc, hχ⟩⟩

/-- The canonical extension, for compatible dual projections, restricts to the
stored character on the kernel. -/
theorem Attached.extension (P : Attached pair A) {M : S.WeilModel} (h : M.Normalized pair)
    {Z : GlobalCentralTorus S.G} (C : A.toAuxiliary.Central Z)
    {e : Z.Z.toGrp ⟶ S.twist.star.G} (he : S.IsStarEmbedding Z e)
    (Q : C.TorusProjection) (U : CentralDualProjection S.projection.toMonoidHom S.dualModel e)
    (hQ : C.IsKernelCompatible Q P.proj) (hU : C.IsDualCompatible U) :
    ∃ χ, C.IsCanonicalExtension pair Q U χ ∧ ∀ y : A.toAuxiliary.KernelPoints,
      χ.character (affinePointsTarget A.extension.globalKernel.Z.toGrp
        (CommGroupScheme.groupHom C.inject) (CommAlgCat.of F (Adeles F)) y) =
          A.kernelCharacter.character y := by
  obtain ⟨χ, hχ, hr⟩ := Realization.Auxiliary.Central.canonicalExtensionStatement
    S D R A.toAuxiliary Z C e he pair h.toIsGlobalTorusCorrespondence P.proj Q U hQ hU
  exact ⟨χ, hχ, hr _ P.canonical⟩

/-- Existence with the character attached by the specified normalized correspondence,
including the choices unramified outside the prescribed set. -/
def Attached.ExistenceStatement {F : Type} [Field F] [NumberField F] : Prop :=
  ∀ (S : Setting F) (M : S.WeilModel) (pair : GlobalTorusPairingFamily F S.W),
    M.Normalized pair → ∀ (D : S.Datum) (R : Realization D),
      (∃ A : R.QuasiSplitAuxiliary, Nonempty (Attached pair A)) ∧
      ∀ V : Finset (Place F), S.IsUnramifiedOutside D V →
        (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
          IsUnramifiedGroup v (R.localGroup (.inr v))) →
        ∃ A : R.QuasiSplitAuxiliary, Nonempty (Attached pair A) ∧ A.IsUnramifiedOutside V

end Realization.QuasiSplitAuxiliary
end Langlands.Endoscopy.Global
