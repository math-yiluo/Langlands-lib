import Langlands.Correspondence.HenniartLadicTransport
import Langlands.Correspondence.HenniartLadicStatement
import Langlands.Correspondence.HenniartWeilCountCarrierEquiv

/-! # Changing the carrier universe of irreducible ℓ-adic Galois classes -/

noncomputable section

set_option autoImplicit false

universe uK uΩ uV uW

namespace Langlands.Henniart.LocalNumerical

open FiniteRepresentation
open Weil.Local.SepClosed

variable (K : Type uK) [Field K] (Ω : Type uΩ) [Field Ω] [Algebra K Ω]
  (ℓ : ℕ) [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ
local notation "Γ" => Ω ≃ₐ[K] Ω

private abbrev LadicCertificate (A : FiniteRepresentation.{0, uΩ, uV} E Γ) : Prop :=
  IsLadicContinuous ℓ A ∧ IsLadicDefinedOverFiniteExtension ℓ A ∧
    Representation.IsIrreducible A.representation

private def carrierModel (A : FiniteRepresentation.{0, uΩ, uV} E Γ) :
    FiniteRepresentation.{0, uΩ, uW} E Γ :=
  (exists_finiteRepresentation_equiv.{uΩ, uV, uW} ℓ A).choose

private def carrierModelEquiv (A : FiniteRepresentation.{0, uΩ, uV} E Γ) :
    FiniteRepresentation.Equiv A (carrierModel K Ω ℓ A : FiniteRepresentation.{0, uΩ, uW} E Γ) :=
  (exists_finiteRepresentation_equiv.{uΩ, uV, uW} ℓ A).choose_spec.some

private def transportObject
    (A : {A : FiniteRepresentation.{0, uΩ, uV} E Γ // LadicCertificate K Ω ℓ A}) :
    {B : FiniteRepresentation.{0, uΩ, uW} E Γ // LadicCertificate K Ω ℓ B} :=
  let e := carrierModelEquiv.{uK, uΩ, uV, uW} K Ω ℓ A.val
  ⟨carrierModel K Ω ℓ A.val, A.property.1.of_equiv ℓ e,
    A.property.2.1.of_equiv ℓ e, isIrreducible_of_equiv ℓ e A.property.2.2⟩

private def transportClass :
    IsomorphismClassesWith (LadicCertificate.{uK, uΩ, uV} K Ω ℓ) →
      IsomorphismClassesWith (LadicCertificate.{uK, uΩ, uW} K Ω ℓ) :=
  Quotient.map (transportObject K Ω ℓ) fun A B ⟨e⟩ =>
    ⟨((carrierModelEquiv K Ω ℓ A.val).symm.trans e).trans (carrierModelEquiv K Ω ℓ B.val)⟩

private theorem transportClass_rank
    (c : IsomorphismClassesWith (LadicCertificate.{uK, uΩ, uV} K Ω ℓ)) :
    classRank (forgetPropertyClass _ (transportClass.{uK, uΩ, uV, uW} K Ω ℓ c)) =
      classRank (forgetPropertyClass _ c) := by
  induction c using Quotient.inductionOn with
  | h A => exact (rank_eq_of_equiv (carrierModelEquiv.{uK, uΩ, uV, uW} K Ω ℓ A.val)).symm

private theorem transportClass_cancel
    (c : IsomorphismClassesWith (LadicCertificate.{uK, uΩ, uV} K Ω ℓ)) :
    transportClass.{uK, uΩ, uW, uV} K Ω ℓ (transportClass.{uK, uΩ, uV, uW} K Ω ℓ c) = c := by
  induction c using Quotient.inductionOn with
  | h A =>
    let e := carrierModelEquiv.{uK, uΩ, uV, uW} K Ω ℓ A.val
    let f := carrierModelEquiv.{uK, uΩ, uW, uV} K Ω ℓ (carrierModel.{uK, uΩ, uV, uW} K Ω ℓ A.val)
    exact Quotient.sound ⟨(e.trans f).symm⟩

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω]

/-- Change the carrier universe of the irreducible ℓ-adic Galois classes of rank `n`. -/
def ladicCarrierEquiv (n : ℕ+) :
    IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ n ≃ IrreducibleLadicClass.{uK, uΩ, uW} K Ω ℓ n where
  toFun c := ⟨transportClass K Ω ℓ c.val, (transportClass_rank K Ω ℓ c.val).trans c.property⟩
  invFun c := ⟨transportClass K Ω ℓ c.val, (transportClass_rank K Ω ℓ c.val).trans c.property⟩
  left_inv c := Subtype.ext (transportClass_cancel.{uK, uΩ, uV, uW} K Ω ℓ c.val)
  right_inv c := Subtype.ext (transportClass_cancel.{uK, uΩ, uW, uV} K Ω ℓ c.val)

/-- A representative of the image is exactly a representation in the new carrier
universe that is equivalent to a representative of the original class. -/
theorem ladicCarrierEquiv_rep_iff {n : ℕ+}
    (ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ n)
    (A : FiniteRepresentation.{0, uΩ, uV} E Γ) (B : FiniteRepresentation.{0, uΩ, uW} E Γ)
    (hA : ladicClassForget K Ω ℓ ρ = classOf A) :
    ladicClassForget K Ω ℓ (ladicCarrierEquiv.{uK, uΩ, uV, uW} K Ω ℓ n ρ) = classOf B ↔
      Nonempty (FiniteRepresentation.Equiv A B) := by
  obtain ⟨c, hc⟩ := ρ
  induction c using Quotient.inductionOn with
  | h C =>
    change classOf C.val = classOf A at hA
    obtain ⟨a⟩ := (classOf_eq_iff C.val A).mp hA
    change classOf (carrierModel.{uK, uΩ, uV, uW} K Ω ℓ C.val) = classOf B ↔ _
    rw [classOf_eq_iff]
    let e := a.symm.trans (carrierModelEquiv.{uK, uΩ, uV, uW} K Ω ℓ C.val)
    exact ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩

/-- Change of carrier commutes with every continuous unramified ℓ-adic twist. -/
theorem ladicCarrierEquiv_unramifiedTwist {k : ℕ} (χ : ladicUnramifiedCharacters K Ω ℓ)
    (ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ k.succPNat) :
    ladicCarrierEquiv.{uK, uΩ, uV, uW} K Ω ℓ k.succPNat (ladicUnramifiedTwist K Ω ℓ k χ ρ) =
      ladicUnramifiedTwist K Ω ℓ k χ (ladicCarrierEquiv.{uK, uΩ, uV, uW} K Ω ℓ k.succPNat ρ) := by
  let τ := ladicCarrierEquiv.{uK, uΩ, uV, uW} K Ω ℓ k.succPNat ρ
  obtain ⟨A, hA⟩ := Quotient.exists_rep (ladicClassForget K Ω ℓ ρ)
  obtain ⟨B, hB⟩ := Quotient.exists_rep (ladicClassForget K Ω ℓ τ)
  change classOf A = _ at hA
  change classOf B = _ at hB
  obtain ⟨e⟩ := (ladicCarrierEquiv_rep_iff K Ω ℓ ρ A B hA.symm).mp hB.symm
  apply Subtype.ext
  apply forgetPropertyClass_injective _
  change ladicClassForget K Ω ℓ _ = ladicClassForget K Ω ℓ (ladicUnramifiedTwist K Ω ℓ k χ τ)
  rw [ladicClassForget_unramifiedTwist, ← hB, twistClassEquiv_classOf]
  exact (ladicCarrierEquiv_rep_iff K Ω ℓ (ladicUnramifiedTwist K Ω ℓ k χ ρ)
    (FiniteRepresentation.twist χ.val.toMonoidHom A) (FiniteRepresentation.twist χ.val.toMonoidHom B)
    (by rw [ladicClassForget_unramifiedTwist, ← hA, twistClassEquiv_classOf])).mpr
      ⟨FiniteRepresentation.twistEquiv χ.val.toMonoidHom e⟩

private theorem hasSwan_of_carrierEquiv (ι : E →+* ℂ) {k s : ℕ}
    (ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ k.succPNat)
    (h : LadicHasSwan K Ω ℓ ι ρ s) :
    LadicHasSwan K Ω ℓ ι (ladicCarrierEquiv.{uK, uΩ, uV, uW} K Ω ℓ k.succPNat ρ) s := by
  let τ := ladicCarrierEquiv.{uK, uΩ, uV, uW} K Ω ℓ k.succPNat ρ
  obtain ⟨σ, hσ, hs⟩ := h
  obtain ⟨A, hA⟩ := Quotient.exists_rep (ladicClassForget K Ω ℓ ρ)
  obtain ⟨B, hB⟩ := Quotient.exists_rep (ladicClassForget K Ω ℓ τ)
  change classOf A = _ at hA
  change classOf B = _ at hB
  obtain ⟨e⟩ := (ladicCarrierEquiv_rep_iff K Ω ℓ ρ A B hA.symm).mp hB.symm
  let := IsSepClosure.sep_closed K (K := Ω)
  let π := (localProjection K Ω).toMonoidHom
  let eW : FiniteRepresentation.Equiv (restrict π A) (restrict π B) :=
    Representation.Equiv.mk e.toLinearEquiv fun w => e.isIntertwining' (π w)
  refine ⟨weilCarrierEquiv.{uK, uΩ, uV, uW} K Ω k.succPNat σ, ?_,
    (hasWeilSwan_weilCarrierEquiv_iff K Ω σ).mpr hs⟩
  rw [← hA] at hσ
  rw [← hB]
  exact (continuousIrreducibleCarrierEquiv_rep_iff σ
    (ladicScalarExtension ℓ ι (restrict π A)) (ladicScalarExtension ℓ ι (restrict π B)) hσ).mpr
    ⟨ladicScalarExtensionEquiv ℓ ι eW⟩

/-- A change of carrier preserves and reflects the natural Swan predicate
for every supplied coefficient embedding. -/
theorem ladicHasSwan_carrierEquiv_iff (ι : E →+* ℂ) {k s : ℕ}
    (ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ k.succPNat) :
    LadicHasSwan K Ω ℓ ι (ladicCarrierEquiv.{uK, uΩ, uV, uW} K Ω ℓ k.succPNat ρ) s ↔
      LadicHasSwan K Ω ℓ ι ρ s := by
  let e := ladicCarrierEquiv.{uK, uΩ, uV, uW} K Ω ℓ k.succPNat
  constructor
  · intro h
    have h' : LadicHasSwan K Ω ℓ ι (e.symm (e ρ)) s := hasSwan_of_carrierEquiv K Ω ℓ ι (e ρ) h
    simpa only [_root_.Equiv.symm_apply_apply] using h'
  · exact hasSwan_of_carrierEquiv K Ω ℓ ι ρ

/-- The equivalence of irreducible ℓ-adic Galois classes with a fixed rank and Swan exponent. -/
def ladicSwanCarrierEquiv (ι : E →+* ℂ) (k s : ℕ) :
    {ρ : IrreducibleLadicClass.{uK, uΩ, uV} K Ω ℓ k.succPNat // LadicHasSwan K Ω ℓ ι ρ s} ≃
      {ρ : IrreducibleLadicClass.{uK, uΩ, uW} K Ω ℓ k.succPNat // LadicHasSwan K Ω ℓ ι ρ s} :=
  _root_.Equiv.subtypeEquiv (ladicCarrierEquiv K Ω ℓ k.succPNat)
    fun ρ => (ladicHasSwan_carrierEquiv_iff K Ω ℓ ι ρ).symm

end Langlands.Henniart.LocalNumerical

namespace Langlands.Henniart

open LocalNumerical

/-- Laumon's twist-equivariant rank shift can be proved in any fixed carrier
universe and transferred to any other carrier universe. -/
theorem laumonLadicTwistBijection_of_carrierUniverse
    (h : LaumonLadicTwistBijectionStatement.{uK, uV}) :
    LaumonLadicTwistBijectionStatement.{uK, uW} := by
  intro 𝓀 _ _ ℓ _ hℓ ι k s hs
  let X := LaurentSeries 𝓀
  let : ValuativeRel X := LocalField.Laurent.valuativeRel 𝓀
  let Ω := SeparableClosure X
  obtain ⟨Φ, hΦ⟩ := h 𝓀 ℓ hℓ ι k s hs
  let eA := ladicSwanCarrierEquiv.{uK, uK, uV, uW} X Ω ℓ ι k s
  let eB := ladicSwanCarrierEquiv.{uK, uK, uV, uW} X Ω ℓ ι (k + s) s
  refine ⟨(eA.symm.trans Φ).trans eB, ?_⟩
  intro χ ρ
  obtain ⟨a, rfl⟩ := eA.surjective ρ
  obtain ⟨ha, hΦa⟩ := hΦ χ a
  let a' : {ρ : IrreducibleLadicClass.{uK, uK, uV} X Ω ℓ k.succPNat //
      LadicHasSwan X Ω ℓ ι ρ s} := ⟨ladicUnramifiedTwist X Ω ℓ k χ a.val, ha⟩
  have hA : (eA a').val = ladicUnramifiedTwist X Ω ℓ k χ (eA a).val :=
    ladicCarrierEquiv_unramifiedTwist X Ω ℓ χ a.val
  refine ⟨hA ▸ (eA a').property, ?_⟩
  have hA' : ⟨_, hA ▸ (eA a').property⟩ = eA a' := Subtype.ext hA.symm
  rw [hA']
  simp only [_root_.Equiv.trans_apply, _root_.Equiv.symm_apply_apply]
  change (Φ a').val = _ at hΦa
  change ladicCarrierEquiv X Ω ℓ (k + s).succPNat (Φ a').val = _
  rw [hΦa, ladicCarrierEquiv_unramifiedTwist]
  rfl

end Langlands.Henniart
