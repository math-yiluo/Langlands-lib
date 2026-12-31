import Langlands.ClassFieldTheory.Local.WeilTransferReciprocityStatement

/-! # Restriction of quadratic-extension characters via squares of Weil elements -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Weil.Local LocalClassField LocalFactor.RankOne

universe u v

/-- An outside square corresponds to inclusion on units. Constant character value on
all such squares is equivalent to the indicated restriction to the lower field. -/
def LateCMRestrictionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (f : F.Carrier →ₐ[Padic p] E.Carrier), extensionDegree F E f = 2 →
    ∀ (a : ReciprocityCandidate F) (b : ReciprocityCandidate E),
    GeometricWeilReciprocityRelation F F.canonicalTopologicalData a →
    GeometricWeilReciprocityRelation E E.canonicalTopologicalData b →
    let ι := extensionWeilMap F E f
    let H := ι.toMonoidHom.range
    let i := Units.map f.toRingHom.toMonoidHom
    (∀ x : localWeilGroup F, x ∉ H → ∀ y : localWeilGroup E, ι y = x ^ 2 →
      reciprocityUnits E b y = i (reciprocityUnits F a x)) ∧
    ∀ (χ : E.Carrierˣ →* ℂˣ) (s : ℂˣ),
      (∀ x : localWeilGroup F, x ∉ H → ∀ y : localWeilGroup E, ι y = x ^ 2 →
        χ (reciprocityUnits E b y) = s) ↔
      ∀ x : localWeilGroup F, χ (i (reciprocityUnits F a x)) = if x ∈ H then 1 else s

end Langlands.Endoscopy.Classification
