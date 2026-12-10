import Langlands.Global.SimilitudeNormMultiplierScheme
import Langlands.Shimura.Unitary.RationalGroupScheme

/-! # The norm and multiplier homomorphism of similitude group schemes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.CentralSimple Langlands.GroupScheme Langlands.ReducedNorm
open Langlands.Shimura
open Langlands.GroupScheme.SU3Root (conjugation)
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.CentralSimple.UnitaryPoints

open AlgebraInvolution.SchemeModel

variable {k F E B : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [FiniteDimensional k F] [FiniteDimensional F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra k B] [Algebra F B] [Algebra E B]
  [IsScalarTower k F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ k B)
  (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
  (h : ∀ a : B, σ a = τ a)
  (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))

local notation "Base" => Spec (CommRingCat.of k)

private abbrev sections (T : Over Base) : CommAlgCat (CommRingCat.of k) :=
  ((algΓ (CommRingCat.of k)).obj T).unop

local notation "Target" => restrictedNormMultiplierGroupScheme k F E (reducedDegree E B)

private def normMultiplierPoint (T : Over Base) :
    (T ⟶ (groupScheme b σ).X) →* (T ⟶ (Target).X) :=
  (restrictedNormMultiplierPointsEquiv k F E _ T).symm.toMonoidHom.comp
    ((restrictedNormMultiplierMap (sections T) σ τ h hτ).comp (pointsEquiv b σ T).toMonoidHom)

private theorem normMultiplierPoint_naturality {T T' : Over Base} (a : T' ⟶ T)
    (x : T ⟶ (groupScheme b σ).X) :
    normMultiplierPoint b σ τ h hτ T' (a ≫ x) =
      a ≫ normMultiplierPoint b σ τ h hτ T x := by
  apply (restrictedNormMultiplierPointsEquiv k F E (reducedDegree E B) T').injective
  rw [restrictedNormMultiplierPointsEquiv_naturality]
  simp only [normMultiplierPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, pointsEquiv_naturality]
  exact restrictedNormMultiplierMap_naturality σ τ h hτ
    ((algΓ (CommRingCat.of k)).map a).unop.hom (pointsEquiv b σ T x)

/-- The reduced norm and multiplier define a homomorphism from the
similitude group scheme to the scheme of pairs satisfying the norm equation. -/
def restrictedNormMultiplierHom : groupScheme b σ ⟶ Target :=
  homOfPoints (normMultiplierPoint b σ τ h hτ) (normMultiplierPoint_naturality b σ τ h hτ)

/-- The scheme homomorphism induces the restricted norm and multiplier on every test scheme. -/
theorem restrictedNormMultiplierHom_points (T : Over Base) (x : T ⟶ (groupScheme b σ).X) :
    restrictedNormMultiplierPointsEquiv k F E (reducedDegree E B) T
      (x ≫ (restrictedNormMultiplierHom b σ τ h hτ).hom.hom) =
      restrictedNormMultiplierMap (sections T) σ τ h hτ (pointsEquiv b σ T x) := by
  rw [restrictedNormMultiplierHom, comp_homOfPoints]
  exact (restrictedNormMultiplierPointsEquiv k F E _ T).apply_symm_apply _

/-- On every test scheme the kernel points identify with special unitary
points over the tensor product of its section algebra with the fixed field. -/
def restrictedNormMultiplierKernelPointsEquiv (T : Over Base) :
    (T ⟶ (kernel (restrictedNormMultiplierHom b σ τ h hτ)).X) ≃*
      specialUnitaryPoints E (asFirstKind τ) (F ⊗[k] sections T) := by
  let f := restrictedNormMultiplierHom b σ τ h hτ
  let e := pointsEquiv b σ T
  let K := ((yonedaGrp.map f).app (op T)).hom.ker
  have hK : K.map e.toMonoidHom = (restrictedNormMultiplierMap (sections T) σ τ h hτ).ker := by
    ext g
    rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker]
    change e.symm g ≫ f.hom.hom = (1 : T ⟶ (Target).X) ↔ _
    rw [← (restrictedNormMultiplierPointsEquiv k F E (reducedDegree E B) T).injective.eq_iff,
      map_one, restrictedNormMultiplierHom_points]
    change restrictedNormMultiplierMap (sections T) σ τ h hτ (e (e.symm g)) = 1 ↔ _
    rw [e.apply_symm_apply]
  exact (kernelPointsEquiv f T).trans ((e.subgroupMap K).trans
    ((MulEquiv.subgroupCongr hK).trans
      (specialUnitaryEquivRestrictedNormMultiplierKernel (sections T) σ τ h hτ).symm))

end Langlands.CentralSimple.UnitaryPoints

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple.UnitaryPoints
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

/-- The target scheme shared by a rational similitude group and its hermitian twists. -/
def rationalNormMultiplierGroupScheme : GroupScheme (Spec (CommRingCat.of ℚ)) := by
  letI := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierGroupScheme ℚ σ.rationalFixedCenter (RationalCenter B)
    (reducedDegree (RationalCenter B) B)

/-- The rational reduced norm and multiplier as a group-scheme homomorphism. -/
def rationalNormMultiplierHom :
    SchemeModel.groupScheme b σ ⟶ σ.rationalNormMultiplierGroupScheme hσ := by
  letI := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierHom (E := RationalCenter B) b σ σ.overRationalFixedCenter
    (fun _ => rfl) (σ.apply_center_eq_conjugation hσ)

/-- The reduced norm and multiplier of a hermitian twist map to the common target scheme. -/
def rationalTwistNormMultiplierHom (h : Bˣ) (hh : σ (h : B) = h) :
    SchemeModel.groupScheme b (σ.hermitianTwist h hh) ⟶ σ.rationalNormMultiplierGroupScheme hσ := by
  letI := σ.isQuadraticExtension_rationalFixedCenter hσ
  exact restrictedNormMultiplierHom (E := RationalCenter B) b (σ.hermitianTwist h hh)
    (σ.overRationalFixedCenter.adjoint h hh) (fun _ => rfl)
    (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ))

end Langlands.Shimura.AlgebraInvolution
