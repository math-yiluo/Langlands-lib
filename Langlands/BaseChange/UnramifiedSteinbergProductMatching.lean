import Langlands.BaseChange.SteinbergUnramifiedParameterUniqueness
import Langlands.JacquetLanglands.TransferInputs.MatchingTwists
import Langlands.Representation.Classification.SquareIntegrableUnitarityProof
import Langlands.Representation.Classification.SupercuspidalSupportCharacterTwist
import Langlands.Representation.Classification.TemperedBlockUniquenessProof

/-! # Matching normalized products of unramified Steinberg factors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Classification GeneralLinear Unramified _root_.CategoryTheory
open CyclicCenteredSteinberg

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

/-- Normalized parabolic induction of centered Steinberg blocks with the
specified unramified determinant twists. -/
abbrev unramifiedSteinbergProduct {n : ℕ} (B : BlockShape n) (z : Fin B.length → ℂˣ) :
    SmoothRep.{0,u,max u v} ℂ (GeneralLinear n F.Carrier) :=
  ((T).normalizedProductInductionFunctor B).obj
    (fun i => unramifiedSteinbergFactor.{u,v} F (z i) (B.size i) (B.positive i))

private theorem factor_properties {n : ℕ} (hn : 0 < n) (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) :
    let A := unramifiedSteinbergFactor.{u,v} F z n hn
    A.representation.IsIrreducible ∧ (T).IsSquareIntegrable A.representation ∧
      IsUnitarizable A.representation := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  let S := steinberg.{u,v} F d
  let χ := (T).determinantUnramifiedCharacter (d + 1) z
  obtain ⟨hSi, hSq⟩ := steinberg_properties F d
  have hi : (twist χ S.representation).IsIrreducible :=
    (isIrreducible_twist_iff χ S.representation).2 hSi
  have hsq : (T).IsSquareIntegrable (twist χ S.representation) :=
    hSq.unitaryTwist χ ((T).isOpen_ker_determinantUnramifiedCharacter (d + 1) z)
      ((T).norm_determinantUnramifiedCharacter (d + 1) z hz)
  exact ⟨hi, hsq, glSquareIntegrableUnitarity p F T _ hn _ _ hi hsq⟩

private theorem factor_rankCast_iso_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a = b) (z w : ℂˣ) :
    Nonempty ((h ▸ unramifiedSteinbergFactor.{u,v} F z a ha) ≅
      unramifiedSteinbergFactor.{u,v} F w b hb) ↔ z = w := by
  cases h
  constructor
  · rintro ⟨e⟩
    exact unramifiedSteinbergParameter_eq_of_equiv F ha (SmoothRep.equivOfIso e)
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- Unitary Steinberg products are isomorphic exactly when their blocks match
in both rank and parameter, with multiplicity. -/
theorem unramifiedSteinbergProduct_iso_iff {n : ℕ} (hn : 0 < n) (B C : BlockShape n)
    (z : Fin B.length → ℂˣ) (w : Fin C.length → ℂˣ)
    (hz : ∀ i, ‖(z i : ℂ)‖ = 1) (hw : ∀ j, ‖(w j : ℂ)‖ = 1) :
    Nonempty (unramifiedSteinbergProduct.{u,v} F B z ≅ unramifiedSteinbergProduct.{u,v} F C w) ↔
      ∃ (e : Fin B.length ≃ Fin C.length),
        (∀ i, B.size i = C.size (e i)) ∧ ∀ i, z i = w (e i) := by
  rw [unramifiedSteinbergProduct, unramifiedSteinbergProduct,
    temperedBlockUniqueness.{u,v} F T n hn B C _ _
      (fun i => factor_properties.{u,v} F (B.positive i) (z i) (hz i))
      (fun j => factor_properties.{u,v} F (C.positive j) (w j) (hw j))]
  refine exists_congr fun e => ?_
  constructor
  · rintro ⟨h, hiso⟩
    exact ⟨h, fun i => (factor_rankCast_iso_iff.{u,v} F (B.positive i) (C.positive (e i))
      (h i) (z i) (w (e i))).mp (hiso i)⟩
  · rintro ⟨h, hzw⟩
    exact ⟨h, fun i => (factor_rankCast_iso_iff.{u,v} F (B.positive i) (C.positive (e i))
      (h i) (z i) (w (e i))).mpr (hzw i)⟩

set_option maxHeartbeats 800000 in
private def factorTwistIso {n : ℕ} (hn : 0 < n) (ζ z : ℂˣ) :
    ((unramifiedSteinbergFactor.{u,v} F z n hn).twist ((T).determinantUnramifiedCharacter n ζ)
      ((T).isOpen_ker_determinantUnramifiedCharacter n ζ)) ≅
    unramifiedSteinbergFactor.{u,v} F (ζ * z) n hn := by
  cases n with
  | zero => exact (Nat.not_lt_zero 0 hn).elim
  | succ d =>
    apply SmoothRep.mkIso
    apply equivOfRepresentationEq
    change twist ((T).determinantUnramifiedCharacter (d + 1) ζ)
        (twist ((T).determinantUnramifiedCharacter (d + 1) z) (steinberg.{u,v} F d).representation) =
      twist ((T).determinantUnramifiedCharacter (d + 1) (ζ * z)) (steinberg.{u,v} F d).representation
    rw [twist_twist, (T).determinantUnramifiedCharacter_mul]

/-- An unramified determinant twist multiplies the parameter of every block
in the normalized Steinberg product. -/
def unramifiedSteinbergProductTwistIso {n : ℕ} (B : BlockShape n) (z : Fin B.length → ℂˣ)
    (ζ : ℂˣ) :
    ((unramifiedSteinbergProduct.{u,v} F B z).twist ((T).determinantUnramifiedCharacter n ζ)
      ((T).isOpen_ker_determinantUnramifiedCharacter n ζ)) ≅
    unramifiedSteinbergProduct.{u,v} F B (fun i => ζ * z i) :=
  (T).normalizedProductCharacterTwistIso B
      ⟨(T).unramifiedCharacter ζ, (T).isOpen_ker_unramifiedCharacter ζ⟩
      (fun i => unramifiedSteinbergFactor.{u,v} F (z i) (B.size i) (B.positive i)) ≪≫
    ((T).normalizedProductInductionFunctor B).mapIso
      (Pi.isoMk fun i => factorTwistIso F (B.positive i) ζ (z i))

/-- Stability under a unitary unramified determinant twist is equivalent
to a rank-preserving permutation of the parameters by multiplication. -/
def UnramifiedSteinbergProductMatchingStatement : Prop :=
  ∀ {n : ℕ} (_ : 0 < n) (B : BlockShape n) (z : Fin B.length → ℂˣ)
    (ζ : ℂˣ), (∀ i, ‖(z i : ℂ)‖ = 1) → ‖(ζ : ℂ)‖ = 1 →
    (Nonempty (((unramifiedSteinbergProduct.{u,v} F B z).twist
        ((T).determinantUnramifiedCharacter n ζ)
        ((T).isOpen_ker_determinantUnramifiedCharacter n ζ)) ≅
      unramifiedSteinbergProduct.{u,v} F B z) ↔
      ∃ (e : Equiv.Perm (Fin B.length)), (∀ i, B.size i = B.size (e i)) ∧
        ∀ i, ζ * z i = z (e i))

theorem unramifiedSteinbergProductMatching : UnramifiedSteinbergProductMatchingStatement.{u,v} F := by
  intro n hn B z ζ hz hζ
  refine Iff.trans ?_ (unramifiedSteinbergProduct_iso_iff F hn B B
    (fun i => ζ * z i) z (fun i => by rw [Units.val_mul, norm_mul, hζ, hz i, one_mul]) hz)
  let e := unramifiedSteinbergProductTwistIso.{u,v} F B z ζ
  exact ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩

end Langlands.BaseChange
