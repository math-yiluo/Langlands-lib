import Langlands.GroupScheme.IntegralModel.PinnedIntegralAction
import Langlands.GroupScheme.IntegralModel.PinnedComparison
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # Stability of the integral points of a pinned realization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1200000

universe u

namespace Langlands.GroupScheme

namespace AffinePinnedModel

variable (M : AffinePinnedModel.{u}) (K : Type u) [Field K] [Algebra M.ring K]
    (a : (M.fieldPinning K).Iso (M.fieldPinning K))

/-- The automorphism of integral sections supplied by a choice of lift of a
pinned automorphism of the field fibre. -/
def fieldPinningSectionAut : MulAut (rationalPoints M.group) :=
  rationalPoints.mapEquiv (M.exists_lift_fieldPinning_aut K a).choose

/-- Extension of sections intertwines the chosen lift and the original
pinned field automorphism. -/
theorem baseChange_fieldPinningSectionAut (y : rationalPoints M.group) :
    baseChangeSectionHom (algebraBaseMap M.ring K) M.group (M.fieldPinningSectionAut K a y) =
        rationalPoints.map a.groupIso.hom
          (baseChangeSectionHom (algebraBaseMap M.ring K) M.group y) := by
  let φ := (M.exists_lift_fieldPinning_aut K a).choose
  change baseChangeSectionHom _ M.group (y ≫ φ.hom.hom.hom) = _
  rw [baseChangeSectionHom_naturality, ← (M.exists_lift_fieldPinning_aut K a).choose_spec]
  rfl

end AffinePinnedModel

namespace SplitPinning.IntegralRealization

open IntegralModel GaloisPointComparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

local notation "E" => inertiaFixedField F
local notation "R" => fixedFieldIntegers F

private local instance : IsAffineHom (baseChanged F E G).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd G.X.hom (baseMap F E)))

/-- If coefficient conjugation and a pinned automorphism describe the Galois
operation, this operation preserves the image of the integral sections. -/
theorem CompatibleAction.stable {p : SplitPinning (baseChanged F E G)}
    {D : p.IntegralRealization R} {σ : E ≃ₐ[F] E} (h : D.CompatibleAction (G := G) σ)
    (x : rationalPoints (baseChanged F E G)) (hx : x ∈ D.model.integralPoints) :
    rationalConjugate F E G σ x ∈ D.model.integralPoints := by
  let : Algebra D.integral.ring R := D.scalar
  let : Algebra (D.integral.scalarExtension R).ring E := inferInstanceAs (Algebra R E)
  let M : AffinePinnedModel.{u} := D.integral.scalarExtension R
  obtain ⟨a, ha⟩ := h
  obtain ⟨x₀, rfl⟩ := (D.model.mem_integralPoints x).mp hx
  let f := algebraBaseMap D.integral.ring R
  let g := algebraBaseMap R E
  let α := Spec.map (CommRingCat.ofHom (integerEnd σ))
  have hα : α ≫ f = f := spec_map_integer_base D.integerRing (integerEnd σ)
  let y₀ := conjugateSection D.integral.group f α hα x₀
  have he := sectionProjection_conjugate D.integral.group f g α hα _ (spec_integerEnd σ) x₀
  have hc := ha (baseChangeSectionHom g M.group x₀) (baseChangeSectionHom g M.group y₀) he
  have hz := M.baseChange_fieldPinningSectionAut E a y₀
  refine (D.model.mem_integralPoints _).mpr ⟨M.fieldPinningSectionAut E a y₀, ?_⟩
  exact (congrArg (rationalPoints.map D.iso.groupIso.hom) hz).trans hc.symm

/-- Compatibility at each field automorphism suffices for the stable model
condition used in unramified descent. -/
theorem hasStableUnramifiedModel {p : SplitPinning (baseChanged F E G)}
    (D : p.IntegralRealization R) (h : ∀ σ, D.CompatibleAction (G := G) σ) :
    HasStableUnramifiedModel G :=
  ⟨D.model, D.reductive, fun σ => (h σ).stable⟩

end SplitPinning.IntegralRealization

end Langlands.GroupScheme
