import Langlands.BaseChange.HoweFactorizationResultantOrder
import Langlands.BaseChange.HoweFactorizationResultantScaleParity
import Langlands.Weil.Local.ExtensionResidue
import Mathlib.RingTheory.Norm.Transitivity

/-! # The scale and residual parities of a coefficient-conjugate resultant -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IntermediateField _root_.Polynomial ValuativeRel Weil.Local
open scoped IntermediateField

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) :
    PadicField p where
  Carrier := L

private abbrev intermediateInclusion {E M : IntermediateField F.Carrier K.Carrier}
    (hEM : E ≤ M) : E →ₐ[Padic p] M :=
  (inclusion hEM).restrictScalars (Padic p)

private theorem ord_norm_modEq_of_odd_residueDegree
    (E M : IntermediateField F.Carrier K.Carrier) (hEM : E ≤ M) (x : K.Carrier)
    (hodd : Odd (extensionResidueDegree (intermediatePadicField F K E)
      (intermediatePadicField F K M) (intermediateInclusion F K hEM))) :
    let TE := (intermediatePadicField F K E).canonicalTopologicalData
    let TM := (intermediatePadicField F K M).canonicalTopologicalData
    TE.ord (Algebra.norm E x) ≡ TM.ord (Algebra.norm M x) [ZMOD 2] := by
  let EP := intermediatePadicField F K E
  let MP := intermediatePadicField F K M
  let TE := EP.canonicalTopologicalData
  let TM := MP.canonicalTopologicalData
  let f := extensionResidueDegree EP MP (intermediateInclusion F K hEM)
  let : Algebra E M := (inclusion hEM).toAlgebra
  let : IsScalarTower (Padic p) E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower E M K.Carrier := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FiniteDimensional E M := FiniteDimensional.of_injective
    (IsScalarTower.toAlgHom E M K.Carrier).toLinearMap (algebraMap M K.Carrier).injective
  let : Module.Free E M := Module.Free.of_divisionRing E M
  have hcard := extensionResidueCardinality EP MP (intermediateInclusion F K hEM)
  change TM.residueCardinality = TE.residueCardinality ^ f at hcard
  rw [TM.residueCardinality_eq_pow, TE.residueCardinality_eq_pow, ← pow_mul] at hcard
  have hf : TM.residueDegree = TE.residueDegree * f :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard
  change TE.ord (Algebra.norm E x) ≡ TM.ord (Algebra.norm M x) [ZMOD 2]
  rw [← Algebra.norm_norm (R := E) (S := M) (a := x)]
  have hord := LocalClassField.residueDegree_mul_ord_relative_norm EP MP TE TM (Algebra.norm M x)
  rw [hf, Nat.cast_mul, mul_assoc] at hord
  rw [mul_left_cancel₀ (show (TE.residueDegree : ℤ) ≠ 0 by
    exact_mod_cast TE.residueDegree_pos.ne') hord]
  have hodd' : Odd (f : ℤ) := by exact_mod_cast hodd
  have hmod : (f : ℤ) ≡ 1 [ZMOD 2] := Int.odd_iff.mp hodd'
  simpa only [one_mul] using hmod.mul_right (TM.ord (Algebra.norm M x))

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
private local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

/-- In the nonextending case only the scale parity contributes. In the
extending case with odd relative residue degree the remaining order can be
computed in the compositum. -/
def HoweFactorizationResultantParityStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (E : IntermediateField F.Carrier K.Carrier) {m : ℕ} (b : Module.Basis (Fin m) E K.Carrier)
    (σ : E ≃ₐ[F.Carrier] E) (γ δ : K.Carrierˣ) (y : (subfieldIntegers F.Carrier K.Carrier)ˣ)
    (N : ℕ) (c : F.Carrier),
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    (y : subfieldIntegers F.Carrier K.Carrier) - 1 ∈ subfieldMaximalIdeal F.Carrier K.Carrier →
    (γ : K.Carrier) = (δ : K.Carrier) * ((y : subfieldIntegers F.Carrier K.Carrier) : K.Carrier) →
    F.Carrier⟮(γ : K.Carrier)⟯ = ⊤ → IsUnit (N : 𝒪[F.Carrier]) →
    (δ : K.Carrier) ^ N = algebraMap F.Carrier K.Carrier c → σ ≠ 1 →
    let D := F.Carrier⟮(δ : K.Carrier)⟯
    let M := E ⊔ D
    let TE := (intermediatePadicField F K E).canonicalTopologicalData
    let TD := (intermediatePadicField F K D).canonicalTopologicalData
    let TM := (intermediatePadicField F K M).canonicalTopologicalData
    let a := ((y : subfieldIntegers F.Carrier K.Carrier) : K.Carrier)
    let d := TD.ord (⟨(δ : K.Carrier), mem_adjoin_simple_self F.Carrier (δ : K.Carrier)⟩ : D)
    let s := TE.ord (charpolyResultant (multiplicationMatrix b γ)
      (entrywiseAut σ m (multiplicationMatrix b γ)))
    ((∃ x : E, (x : K.Carrier) ∈ D ∧ σ x ≠ x) → s ≡ (m : ℤ) * d [ZMOD 2]) ∧
    (Odd (extensionResidueDegree (intermediatePadicField F K E)
      (intermediatePadicField F K M) (intermediateInclusion F K (le_sup_left : E ≤ M))) →
      ∀ σ' : M ≃ₐ[F.Carrier] M,
        (∀ x : E, σ' (inclusion le_sup_left x) = inclusion le_sup_left (σ x)) →
        (∀ x : M, (x : K.Carrier) ∈ D → σ' x = x) →
        s ≡ (m : ℤ) * d + TM.ord (Algebra.norm M (aeval a ((minpoly M a).map σ'.toRingHom)))
          [ZMOD 2])

/-- Proof of `HoweFactorizationResultantParityStatement`. -/
theorem howeFactorizationResultantParity :
    HoweFactorizationResultantParityStatement.{u, v} := by
  intro p _ F K _ _ _ E m b σ γ δ y N c he hy hγ ha hN hδ hσ D M TE TD TM a d s
  let z : D := ⟨(δ : K.Carrier), mem_adjoin_simple_self F.Carrier (δ : K.Carrier)⟩
  let t := (m : ℤ) * TE.ord (Algebra.norm E (δ : K.Carrier))
  have hm : Module.finrank E K.Carrier = m := by
    simpa using Module.finrank_eq_card_basis b
  have hscale := howeFactorizationResultantScaleParity p F K E D z he
  change (Module.finrank E K.Carrier : ℤ) * TE.ord (Algebra.norm E (δ : K.Carrier)) ≡
    (Module.finrank E K.Carrier : ℤ) * d [ZMOD 2] at hscale
  rw [hm] at hscale
  have horder := howeFactorizationResultantOrder p F K E b σ γ δ y N c hy hγ ha hN hδ hσ
  constructor
  · intro hmove
    have hs : s = t := horder.2 hmove
    rw [hs]
    exact hscale
  · intro hodd σ' hσ' hfix
    let x := aeval a ((minpoly M a).map σ'.toRingHom)
    have hs : s = t + TE.ord (Algebra.norm E x) := horder.1 σ' hσ' hfix
    rw [hs]
    exact hscale.add (ord_norm_modEq_of_odd_residueDegree F K E M le_sup_left x hodd)

end Langlands.BaseChange
