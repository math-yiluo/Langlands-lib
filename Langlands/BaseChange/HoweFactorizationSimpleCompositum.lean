import Langlands.BaseChange.HoweFactorizationCompositumArithmetic
import Langlands.BaseChange.PadicSubfieldResidueDegree

/-! # The simple field and the compositum in tame Howe descent -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IntermediateField Unramified Weil.Local
open scoped IntermediateField

universe u v

section SimpleField

variable {B : Type u} [Field B] {A : Type v} [Field A] [Algebra B A]

local instance (E D : IntermediateField B A) : Algebra E ↥(E ⊔ D) :=
  (inclusion le_sup_left).toAlgebra

set_option maxHeartbeats 3000000 in
private def howeSimpleCompositum (E : IntermediateField B A) (δ : A) :
    {e : E⟮δ⟯ ≃ₐ[E] ↥(E ⊔ B⟮δ⟯) // ∀ x : E⟮δ⟯, (e x : A) = x} := by
  have h : (E⟮δ⟯).restrictScalars B = E ⊔ B⟮δ⟯ :=
    restrictScalars_adjoin_eq_sup B E ({δ} : Set A)
  have hmem (x : A) : x ∈ E⟮δ⟯ ↔ x ∈ E ⊔ B⟮δ⟯ := SetLike.ext_iff.mp h x
  refine ⟨?_, ?_⟩
  · exact
    { toFun := fun x => ⟨x, (hmem x).mp x.2⟩
      invFun := fun x => ⟨x, (hmem x).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  · exact fun x => Eq.refl (Subtype.val x)

/-- The two descriptions of the lower field have the same elements of the ambient field. -/
def howeSimpleCompositumEquiv (E : IntermediateField B A) (δ : A) :
    E⟮δ⟯ ≃ₐ[E] ↥(E ⊔ B⟮δ⟯) :=
  (howeSimpleCompositum E δ).val

@[simp]
theorem coe_howeSimpleCompositumEquiv (E : IntermediateField B A) (δ : A) (x : E⟮δ⟯) :
    (howeSimpleCompositumEquiv E δ x : A) = x :=
  (howeSimpleCompositum E δ).property x

end SimpleField

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

local notation "B" => F.Carrier
local notation "A" => K.Carrier

private local instance (E : IntermediateField B A) :
    FiniteDimensional (Padic p) E := FiniteDimensional.trans (Padic p) B E

private abbrev intermediatePadicField (E : IntermediateField B A) : PadicField p := ⟨E⟩

private local instance (E : IntermediateField B A) : ValuativeRel E :=
  (intermediatePadicField F K E).canonicalTopologicalData.valuativeRel

private local instance (E : IntermediateField B A) (Q : IntermediateField E A) :
    Algebra (Padic p) Q := inferInstanceAs (Algebra (Padic p) (Q.restrictScalars B))

private local instance (E : IntermediateField B A) (Q : IntermediateField E A) :
    IsScalarTower (Padic p) E Q := IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E : IntermediateField B A) (Q : IntermediateField E A) :
    FiniteDimensional (Padic p) Q := FiniteDimensional.trans (Padic p) E Q

private abbrev relativePadicField (E : IntermediateField B A) (Q : IntermediateField E A) :
    PadicField p := ⟨Q⟩

private local instance (E D : IntermediateField B A) : Algebra E ↥(E ⊔ D) :=
  (inclusion le_sup_left).toAlgebra

private local instance (E D : IntermediateField B A) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField B A) : IsScalarTower E ↥(E ⊔ D) A :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField B A) : IsScalarTower (Padic p) E ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField B A) : FiniteDimensional E ↥(E ⊔ D) :=
  FiniteDimensional.right (Padic p) E ↥(E ⊔ D)

/-- In the Howe descent, the ordinary lower field `E(δ)` has the residue degree of the
compositum over `E` and gives the same dimension of the ambient space over the lower field. -/
def HoweFactorizationSimpleCompositumStatement : Prop :=
  ∀ (E : IntermediateField B A) [IsGalois B E] (δ : A),
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    let D := B⟮δ⟯
    let M := E ⊔ D
    let Q := E⟮δ⟯
    let r := Module.finrank B E
    let f := subfieldResidueDegree B D
    Module.finrank D M = r / Nat.gcd r f ∧
      subfieldResidueDegree E Q = f / Nat.gcd r f ∧
      Module.finrank Q A = Module.finrank M A

set_option maxHeartbeats 1500000 in
theorem howeFactorizationSimpleCompositum : HoweFactorizationSimpleCompositumStatement.{u,v} F K := by
  intro E _ δ hram D M Q r f
  let EP := intermediatePadicField F K E
  let DP := intermediatePadicField F K D
  let MP := intermediatePadicField F K M
  let QP := relativePadicField F K E Q
  let χ : Q ≃ₐ[E] M := howeSimpleCompositumEquiv E δ
  let i : EP.Carrier →ₐ[Padic p] MP.Carrier :=
    (inclusion (le_sup_left : E ≤ M)).restrictScalars (Padic p)
  let j : EP.Carrier →ₐ[Padic p] QP.Carrier :=
    IsScalarTower.toAlgHom (Padic p) E Q
  have hres : QP.canonicalTopologicalData.residueCardinality =
      MP.canonicalTopologicalData.residueCardinality :=
    Nat.card_congr (IsLocalRing.ResidueField.mapEquiv
      (ClassFieldTheory.Local.ArithmeticNormalizationProof.integersEquiv
        (L := QP) (E := MP) (χ.restrictScalars (Padic p)))).toEquiv
  have hdeg : extensionResidueDegree EP QP j = extensionResidueDegree EP MP i := by
    apply Nat.pow_right_injective
      (EP.canonicalTopologicalData.residueCardinality_gt_one)
    change EP.canonicalTopologicalData.residueCardinality ^ extensionResidueDegree EP QP j =
      EP.canonicalTopologicalData.residueCardinality ^ extensionResidueDegree EP MP i
    rw [← extensionResidueCardinality EP QP j, ← extensionResidueCardinality EP MP i]
    exact hres
  obtain ⟨hr, hf'⟩ := howeFactorizationCompositumArithmetic p F K E D hram
  have hf : f = extensionResidueDegree F DP (IsScalarTower.toAlgHom (Padic p) B D) :=
    padicSubfieldResidueDegree p F DP
  rw [← hf] at hr hf'
  refine ⟨hr, ?_, ?_⟩
  · exact (padicSubfieldResidueDegree p EP QP).trans (hdeg.trans hf')
  · have hdim := χ.toLinearEquiv.finrank_eq
    let : Module.Free E M := Module.Free.of_divisionRing E M
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Module.finrank E Q from Module.finrank_pos)
    calc
      Module.finrank E Q * Module.finrank Q A = Module.finrank E A :=
        Module.finrank_mul_finrank E Q A
      _ = Module.finrank E M * Module.finrank M A :=
        (Module.finrank_mul_finrank E M A).symm
      _ = Module.finrank E Q * Module.finrank M A := by rw [hdim]

end Langlands.BaseChange
