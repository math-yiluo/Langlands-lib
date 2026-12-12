import Langlands.ClassFieldTheory.Local.Norms
import Langlands.LocalField.CanonicalTransport
import Mathlib.Analysis.Complex.Circle

/-! # The degree-one extension in the ordinary Howe recurrence -/

noncomputable section

namespace Langlands.BaseChange

open IntermediateField LocalClassField Weil.Local

universe u v

private local instance {B : Type u} [Field B] {A : Type v} [Field A] [Algebra B A]
    (D : IntermediateField B A) : Algebra D ↥((⊥ : IntermediateField B A) ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

section Algebra

variable {B : Type u} [Field B] {A : Type v} [Field A] [Algebra B A]

/-- The inclusion into the compositum with the base field is an isomorphism. -/
def howeBottomCompositumEquiv (D : IntermediateField B A) :
    D ≃ₐ[D] ↥((⊥ : IntermediateField B A) ⊔ D) :=
  AlgEquiv.ofBijective (Algebra.ofId D _) ⟨(algebraMap D _).injective, by
    intro x
    have hmem : (x : A) ∈ D := by
      simpa only [bot_sup_eq] using x.2
    exact ⟨⟨x, hmem⟩, Subtype.ext rfl⟩⟩

theorem howeBottomCompositum_finrank (D : IntermediateField B A) :
    Module.finrank D ↥((⊥ : IntermediateField B A) ⊔ D) = 1 :=
  (howeBottomCompositumEquiv D).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self D)

/-- The rank-one basis consisting of the unit in the lower inducing field. -/
def howeBottomCompositumBasis (D : IntermediateField B A) :
    Module.Basis (Fin (Module.finrank D ↥((⊥ : IntermediateField B A) ⊔ D)))
      D ↥((⊥ : IntermediateField B A) ⊔ D) :=
  ((Module.Basis.singleton (Fin 1) D).map (howeBottomCompositumEquiv D).toLinearEquiv).reindex
    (finCongr (howeBottomCompositum_finrank D).symm)

theorem howeBottomCompositumBasis_repr (D : IntermediateField B A)
    (x : ↥((⊥ : IntermediateField B A) ⊔ D))
    (i : Fin (Module.finrank D ↥((⊥ : IntermediateField B A) ⊔ D))) :
    (howeBottomCompositumBasis D).repr x i = (howeBottomCompositumEquiv D).symm x := by
  simp [howeBottomCompositumBasis]

end Algebra

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (D : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) D := FiniteDimensional.trans (Padic p) F.Carrier D

private abbrev intermediatePadicField {p : ℕ} [Fact p.Prime]
    (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (D : IntermediateField F.Carrier K.Carrier) : PadicField p :=
  ⟨D⟩

private local instance {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    (D : IntermediateField F.Carrier K.Carrier) :
    IsScalarTower (Padic p) D ↥((⊥ : IntermediateField F.Carrier K.Carrier) ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The base field as an intermediate field satisfies the cyclic norm and
unramified hypotheses, and the rank-one basis identifies the lower integer rings. -/
def HoweFactorizationTrivialExtensionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier],
    let E : IntermediateField F.Carrier K.Carrier := ⊥
    let EP := intermediatePadicField F K E
    F.canonicalTopologicalData.ramificationIndex = EP.canonicalTopologicalData.ramificationIndex ∧
      (1 : F.Carrierˣ →* Circle).ker = normSubgroup F.Carrier E ∧
      ∀ (D : IntermediateField F.Carrier K.Carrier)
        (x : ↥(E ⊔ D)),
        let DP := intermediatePadicField F K D
        let MP := intermediatePadicField F K (E ⊔ D)
        x ∈ MP.canonicalTopologicalData.Integers ↔
          ∀ i, (howeBottomCompositumBasis D).repr x i ∈ DP.canonicalTopologicalData.Integers

set_option maxHeartbeats 1500000 in
theorem howeFactorizationTrivialExtension : HoweFactorizationTrivialExtensionStatement.{u,v} := by
  intro p _ F K _ _ _ E EP
  let e : F.Carrier ≃ₐ[F.Carrier] E := (botEquiv F.Carrier K.Carrier).symm
  refine ⟨?_, ?_, ?_⟩
  · have h := PadicField.CanonicalTransport.ord_map F EP (e.restrictScalars (Padic p))
      (algebraMap (Padic p) F.Carrier (p : Padic p))
    rw [AlgEquiv.commutes, F.canonicalTopologicalData.ord_algebraMap,
      EP.canonicalTopologicalData.ord_algebraMap, Padic.valuation_p, mul_one, mul_one] at h
    exact_mod_cast h.symm
  · rw [MonoidHom.ker_one]
    symm
    apply top_le_iff.mp
    intro a _
    refine ⟨Units.map e.toRingHom.toMonoidHom a, ?_⟩
    apply Units.ext
    change Algebra.norm F.Carrier (e (a : F.Carrier)) = a
    rw [show e (a : F.Carrier) = algebraMap F.Carrier E a from e.commutes a,
      Algebra.norm_algebraMap,
      show Module.finrank F.Carrier E = 1 from IntermediateField.finrank_bot, pow_one]
  · intro D x DP MP
    let χ := howeBottomCompositumEquiv D
    have hmem : χ.symm x ∈ DP.canonicalTopologicalData.Integers ↔
        x ∈ MP.canonicalTopologicalData.Integers := by
      rw [← DP.canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers,
        ← MP.canonicalTopologicalData.canonicalNorm_le_one_iff_mem_integers]
      rw [show DP.canonicalNorm (χ.symm x) = MP.canonicalNorm x from
        canonicalNorm_map MP DP (χ.symm.restrictScalars (Padic p)).toAlgHom x]
    simp only [howeBottomCompositumBasis_repr]
    refine ⟨fun hx _ => hmem.mpr hx, fun hx => hmem.mp (hx ?_)⟩
    exact ⟨0, by rw [howeBottomCompositum_finrank]; exact Nat.zero_lt_one⟩

end Langlands.BaseChange
