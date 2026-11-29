import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FieldMonodromyLadicProof
import Mathlib.CategoryTheory.Skeletal

/-! # Isomorphism classes of simple lisse sheaves on a local field -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry CategoryTheory FiniteRepresentation LocalNumerical
open scoped MonoidAlgebra

universe u uV

/-- The full subcategory of simple lisse sheaves on the spectrum of a field. -/
abbrev SimpleFieldLisseSheaves (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] :=
  (show ObjectProperty (ProEtale.LisseSheaf ℓ (Spec (.of K))) from fun G => Simple G).FullSubcategory

variable (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "E" => PadicAlgCl ℓ
local notation "Γ" => Ω ≃ₐ[K] Ω

private theorem exists_monodromyClass (G : SimpleFieldLisseSheaves ℓ K) :
    ∃ c : (Σ k : ℕ, IrreducibleLadicClass.{u, u, uV} K Ω ℓ k.succPNat),
      c.1 + 1 = (fieldMonodromyRepresentation ℓ K Ω G.obj).rank ∧
      ∀ A : FiniteRepresentation.{0, u, uV} E Γ, classOf A = ladicClassForget K Ω ℓ c.2 →
        Nonempty (FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ K Ω G.obj) A) := by
  let h := fieldGaloisToAut_isHomeomorph K Ω
  let A := fieldMonodromyRepresentation ℓ K Ω G.obj
  let : A.representation.IsIrreducible :=
    (simple_iff_isIrreducible_fieldMonodromy ℓ h.surjective G.obj).mp G.property
  let : Nontrivial A := IsSimpleModule.nontrivial E[Γ] A.representation.asModule
  have hpos : 0 < A.rank := Module.finrank_pos
  let k := A.rank - 1
  have hr : k + 1 = A.rank := by dsimp [k]; omega
  obtain ⟨ρ, hρ⟩ :=
    (fieldMonodromy_irreducibleLadicClass ℓ h k.succPNat).2 G.obj G.property hr.symm
  exact ⟨⟨k, ρ⟩, hr, fun B hB => hρ B hB.symm⟩

private def monodromyClass (G : SimpleFieldLisseSheaves ℓ K) :
    Σ k : ℕ, IrreducibleLadicClass.{u, u, uV} K Ω ℓ k.succPNat :=
  (exists_monodromyClass.{u, uV} ℓ K Ω G).choose

private theorem monodromyClass_rep (G : SimpleFieldLisseSheaves ℓ K)
    {A : FiniteRepresentation.{0, u, uV} E Γ}
    (hA : classOf A = ladicClassForget K Ω ℓ (monodromyClass.{u, uV} ℓ K Ω G).2) :
    Nonempty (FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ K Ω G.obj) A) :=
  (exists_monodromyClass.{u, uV} ℓ K Ω G).choose_spec.2 A hA

private theorem rankedClass_ext
    {c d : (Σ k : ℕ, IrreducibleLadicClass.{u, u, uV} K Ω ℓ k.succPNat)}
    (h : ladicClassForget K Ω ℓ c.2 = ladicClassForget K Ω ℓ d.2) :
    c = d := by
  obtain ⟨k, ρ⟩ := c
  obtain ⟨m, τ⟩ := d
  have hr : k + 1 = m + 1 :=
    ρ.property.symm.trans ((congrArg classRank h).trans τ.property)
  obtain rfl := Nat.add_right_cancel hr
  exact congrArg (Sigma.mk k) (Subtype.ext (forgetPropertyClass_injective _ h))

private theorem monodromyClass_eq_of_iso {G H : SimpleFieldLisseSheaves ℓ K} (e : G ≅ H) :
    monodromyClass.{u, uV} ℓ K Ω G = monodromyClass.{u, uV} ℓ K Ω H := by
  obtain ⟨A, hA⟩ := Quotient.exists_rep (ladicClassForget K Ω ℓ (monodromyClass.{u, uV} ℓ K Ω G).2)
  obtain ⟨B, hB⟩ := Quotient.exists_rep (ladicClassForget K Ω ℓ (monodromyClass.{u, uV} ℓ K Ω H).2)
  obtain ⟨eA⟩ := monodromyClass_rep ℓ K Ω G hA
  obtain ⟨eB⟩ := monodromyClass_rep ℓ K Ω H hB
  let i := (show ObjectProperty (ProEtale.LisseSheaf ℓ (Spec (.of K))) from fun G => Simple G).ι
  let f := (fieldMonodromyFunctor ℓ K Ω).mapIso (i.mapIso e)
  have hAB := (classOf_eq_iff A B).mpr ⟨eA.symm.trans ((equivOfIso f).trans eB)⟩
  exact rankedClass_ext ℓ K Ω (hA.symm.trans (hAB.trans hB))

/-- The genuine simple lisse isomorphism classes on `Spec K` correspond by
monodromy to the positive-rank irreducible ℓ-adic Galois classes. -/
def fieldMonodromySimpleClassEquiv :
    Skeleton (SimpleFieldLisseSheaves ℓ K) ≃
      (Σ k : ℕ, IrreducibleLadicClass.{u, u, uV} K Ω ℓ k.succPNat) := by
  let f : Skeleton (SimpleFieldLisseSheaves ℓ K) →
      (Σ k : ℕ, IrreducibleLadicClass.{u, u, uV} K Ω ℓ k.succPNat) :=
    Quotient.lift (monodromyClass ℓ K Ω) fun _ _ ⟨e⟩ => monodromyClass_eq_of_iso ℓ K Ω e
  refine _root_.Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    induction x, y using Quotient.inductionOn₂ with
    | h G H =>
      intro h
      change monodromyClass ℓ K Ω G = monodromyClass ℓ K Ω H at h
      obtain ⟨A, hA⟩ :=
        Quotient.exists_rep (ladicClassForget K Ω ℓ (monodromyClass.{u, uV} ℓ K Ω G).2)
      obtain ⟨eA⟩ := monodromyClass_rep ℓ K Ω G hA
      obtain ⟨eB⟩ := monodromyClass_rep ℓ K Ω H (h ▸ hA)
      let F := fieldMonodromyFunctor ℓ K Ω
      let : F.Full := fieldMonodromyFunctor_full ℓ (fieldGaloisToAut_isHomeomorph K Ω).surjective
      let : F.Faithful := fieldMonodromyFunctor_faithful ℓ K Ω
      exact Quotient.sound ⟨ObjectProperty.isoMk _ (F.preimageIso (isoOfEquiv (eA.trans eB.symm)))⟩
  · rintro ⟨k, ρ⟩
    obtain ⟨G, hG, hρ⟩ :=
      (fieldMonodromy_irreducibleLadicClass ℓ (fieldGaloisToAut_isHomeomorph K Ω) k.succPNat).1 ρ
    let S : SimpleFieldLisseSheaves ℓ K := ⟨G, hG⟩
    refine ⟨toSkeleton S, rankedClass_ext ℓ K Ω ?_⟩
    obtain ⟨A, hA⟩ := Quotient.exists_rep (ladicClassForget K Ω ℓ (monodromyClass.{u, uV} ℓ K Ω S).2)
    obtain ⟨B, hB⟩ := Quotient.exists_rep (ladicClassForget K Ω ℓ ρ)
    obtain ⟨eA⟩ := monodromyClass_rep ℓ K Ω S hA
    obtain ⟨eB⟩ := hρ B hB.symm
    have hAB := (classOf_eq_iff A B).mpr ⟨eA.symm.trans eB⟩
    exact hA.symm.trans (hAB.trans hB)

/-- The rank of the image class is the dimension of the monodromy stalk. -/
theorem fieldMonodromySimpleClassEquiv_rank (G : SimpleFieldLisseSheaves ℓ K) :
    (fieldMonodromySimpleClassEquiv.{u, uV} ℓ K Ω (toSkeleton G)).1 + 1 =
      (fieldMonodromyRepresentation ℓ K Ω G.obj).rank :=
  (exists_monodromyClass.{u, uV} ℓ K Ω G).choose_spec.1

/-- A representative for the image of a simple lisse class is intertwined
with the action on its geometric stalk. -/
theorem fieldMonodromySimpleClassEquiv_rep (G : SimpleFieldLisseSheaves ℓ K)
    {A : FiniteRepresentation.{0, u, uV} E Γ}
    (hA : classOf A = ladicClassForget K Ω ℓ
      (fieldMonodromySimpleClassEquiv.{u, uV} ℓ K Ω (toSkeleton G)).2) :
    Nonempty (FiniteRepresentation.Equiv (fieldMonodromyRepresentation ℓ K Ω G.obj) A) :=
  monodromyClass_rep ℓ K Ω G hA

end Langlands.Henniart.Laumon
