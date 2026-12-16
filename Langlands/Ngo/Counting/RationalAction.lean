import Langlands.Ngo.Counting.TwistedPoint
import WeilConjectures.TraceFormula.Statement

/-!
# Twisted counting for a rational action on a scheme

Use geometric Frobenius on points over the algebraic closure. The automorphism
in the Weil trace formula is the inverse of the twist in the point groupoid.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProEtale.CondensedRing
  Langlands.GroupoidCardinality

namespace Langlands.Ngo.Counting

universe u v

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {P : Type v} [Group P]

/-- A geometric point over the standard geometric point of the base, with an
index specifying the action by automorphisms over the base field. -/
@[ext] structure RationalActionPoint (A : P →* Aut X) where
  val : Spec (.of (AlgebraicClosure k)) ⟶ X.left
  over_base : val ≫ X.hom = specAlgebraicClosure k

namespace RationalActionPoint

variable (A : P →* Aut X)

instance : MulAction P (RationalActionPoint A) where
  smul p x := ⟨x.val ≫ (A p).asIso.hom.left, by simp [Over.w, x.over_base]⟩
  one_smul x := by
    apply RationalActionPoint.ext
    change x.val ≫ (A 1).asIso.hom.left = _
    simp
  mul_smul p q x := by
    apply RationalActionPoint.ext
    change x.val ≫ (A (p * q)).asIso.hom.left = (x.val ≫ (A q).asIso.hom.left) ≫ (A p).asIso.hom.left
    simp

variable [Finite k]

/-- Precomposition with the spectrum map of the inverse of the cardinality power. -/
def frobenius : RationalActionPoint A ≃ RationalActionPoint A where
  toFun x := ⟨(geometricFrobeniusField k).hom ≫ x.val, by simp [x.over_base]⟩
  invFun x := ⟨(geometricFrobeniusField k).inv ≫ x.val, by
    rw [Category.assoc, x.over_base, Iso.inv_comp_eq, geometricFrobeniusField_hom_comp_specAlgebraicClosure]⟩
  left_inv x := by
    apply RationalActionPoint.ext
    change (geometricFrobeniusField k).inv ≫ (geometricFrobeniusField k).hom ≫ x.val = x.val
    simp
  right_inv x := by
    apply RationalActionPoint.ext
    change (geometricFrobeniusField k).hom ≫ (geometricFrobeniusField k).inv ≫ x.val = x.val
    simp

/-- Frobenius commutes with the action since each automorphism is defined over `k`. -/
theorem equivariant (p : P) (x : RationalActionPoint A) :
    frobenius A (p • x) = MulEquiv.refl P p • frobenius A x := by
  apply RationalActionPoint.ext
  exact (Category.assoc (geometricFrobeniusField k).hom x.val (A p).asIso.hom.left).symm

/-- The point equation `p • σ x = x` is equivalent to `p⁻¹ • x = σ x`. -/
def fixedTwistEquiv (p : P) : FixedTwist p (frobenius A) ≃
    frobeniusFixedPoints (A p).asIso.symm 1 where
  toFun x := ⟨x.val.val, x.val.over_base, by
    have h := congrArg RationalActionPoint.val (inv_smul_eq_iff.mpr x.property.symm)
    change x.val.val ≫ (A p⁻¹).asIso.hom.left = (geometricFrobeniusField k).hom ≫ x.val.val at h
    simpa only [map_inv, Aut.inv_asIso, Iso.pow_one] using h⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, by
    symm
    apply inv_smul_eq_iff.mp
    apply RationalActionPoint.ext
    change x.val ≫ (A p⁻¹).asIso.hom.left = (geometricFrobeniusField k).hom ≫ x.val
    simpa only [map_inv, Aut.inv_asIso, Iso.pow_one] using x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The global trace for the Weil unit with automorphism given by the inverse twist. -/
def twistTrace (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (p : P) : PadicAlgCl ℓ :=
  let e := (A p).asIso.symm
  (RingEquiv.ofBijective _ (bijective_pointUnitEndRingHom ℓ (AlgebraicClosure k))).symm <|
    weilStalkTraceAlternatingSum ℓ 1 (specAlgebraicClosure k) (specAlgebraicClosure_comp_pow 1)
      ((weilCompactSupportCohomology ℓ e).obj (weilUnit ℓ e))

end RationalActionPoint

open RationalActionPoint

/-- For a finite constant group, the weighted mass of the twisted points of a
scheme is the character average of the twisted compactly supported traces. -/
def RationalActionCountStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (P : Type v) [Group P] [Fintype P] (A : P →* Aut X),
    ∃ H : IsFinite (TwistedGroupoid (MulEquiv.refl P) (frobenius A) (equivariant A)),
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
        (χ : P →* (PadicAlgCl ℓ)ˣ),
        weightedCard H (twistWeight (MulEquiv.refl P) (frobenius A) (equivariant A) χ
          (fun _ => rfl)) =
        (∑ p, (χ p : PadicAlgCl ℓ) * twistTrace A ℓ p) / (Nat.card P : PadicAlgCl ℓ)

end Langlands.Ngo.Counting
