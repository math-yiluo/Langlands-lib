import Langlands.Stabilization.Geometric.UnipotentProductTransfer
import Langlands.Stabilization.Geometric.UnipotentSummands

/-! # Product summands in the unipotent Levi expansion -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

namespace CoefficientCase.Enlargement

variable (Y : A.Enlargement S) {q : A.ζ.Part S}

/-- The extended index of a nonzero elliptic summand is a product. -/
def IsProduct (x : Y.C.EllipticSummand q) : Prop :=
  ∃ d : A.D.ΔE × Y.I.Stable, Y.I.productE d.1 d.2 = ⟨q, Y.C.summandIndex x⟩

/-- A product occurrence. The same product can come from different auxiliary pairs. -/
abbrev ProductSummand (q : A.ζ.Part S) := {x : Y.C.EllipticSummand q // Y.IsProduct x}

/-- The unique product factors. -/
def factors (x : Y.ProductSummand q) : A.D.ΔE × Y.I.Stable := x.property.choose

theorem factors_eq (x : Y.ProductSummand q) {δ : A.D.ΔE} {l : Y.I.Stable}
    (h : Y.I.productE δ l = ⟨q, Y.C.summandIndex x.val⟩) : Y.factors x = (δ, l) :=
  Y.I.productE_injective (x.property.choose_spec.trans h.symm)

/-- The product transfer law and vanishing of all ordinary product entries
for the remaining extended rows on this part. -/
def ProductLaws (q : A.ζ.Part S) : Prop :=
  Y.ProductTransfer ∧ ∀ x : Y.C.EllipticSummand q, ¬ Y.IsProduct x → ∀ μ k,
    Y.D.transfer ⟨q, Y.C.summandIndex x⟩ (Y.I.product μ k) = 0

/-- The source is a proper admissible stable pair or the distinguished
stable term of the quasi-split group itself. -/
def StableSource (x : Y.ProductSummand q) : Prop :=
  match x.val with
  | .inl a => a.val.val.1 ∈ Y.C.lowerEll ∧
      (Y.C.proper.aux a.val.val.1.1).basis.admissibleΔE a.val.val.1.2.val
  | .inr j => A.G.toMultipleGroup.IsQuasiSplit ∧ (⟨q, j.val⟩ : Y.D.ΔE) ∈ Y.C.Δunip

theorem stableSource_of_comparison (hC : Y.C.EllipticInputs)
    (hrec : CoefficientRecursionStatement.{u,v,w,r}) (hU : Y.C.UnipotentComparison)
    (hq : A.ζ.IsUnipotentPart S q) (x : Y.ProductSummand q) : Y.StableSource x := by
  rcases x with ⟨a | j, _⟩
  · exact hC.2 _ (Y.C.summandCoeff_ne_zero (p := q) (.inl a))
  · exact hU.stableSummand hC hrec hq j

theorem contract_eq_products {E : Type t} [AddCommGroup E] [Module ℂ E]
    (hq : Y.ProductLaws q) (r : A.Z.unramifiedClasses A.V S → ℂ) (b : A.D.Γ → E) :
    Y.contract q r b (Y.C.ellipticVector q) = ∑ x : Y.ProductSummand q,
      (Y.C.summandWeight x.val * Y.C.summandCoeff x.val * Y.transferredIntegral r (Y.factors x).2) •
        A.transferImage b (Y.factors x).1 := by
  rw [Y.C.map_ellipticVector]
  let f := fun x : Y.C.EllipticSummand q => (Y.C.summandWeight x * Y.C.summandCoeff x) •
    Y.contract q r b (Y.D.B q (Y.C.summandIndex x))
  calc
    _ = ∑ x ∈ Finset.univ.filter (Y.IsProduct (q := q)), f x := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hx'
      have hn : ¬ Y.IsProduct x := fun h => hx' (Finset.mem_filter.mpr ⟨hx, h⟩)
      dsimp only [f]
      rw [Y.contract_eq_zero_of_vanish _ _ _ _ (hq.2 x hn), smul_zero]
    _ = ∑ x : Y.ProductSummand q, f x.val := Finset.sum_subtype _ (fun _ => by simp) f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [f]
      rw [Y.contract_product hq.1 _ _ (Y.factors x).1 (Y.factors x).2 x.property.choose_spec,
        ← mul_smul]

end CoefficientCase.Enlargement

namespace OrbitalLevis.Level.IdentityParts

variable {L : OrbitalLevis A} {X : L.Level S} {p : A.ζ.Part A.V} (Q : X.IdentityParts p)

/-- The full group and all proper Levi occurrences. -/
abbrev Term := X.full.ProductSummand Q.full ⊕ Σ i, (X.sub i).ProductSummand (Q.sub i)

/-- The endoscopic coefficient without either multiplicity. -/
def coeff : Q.Term → ℂ
  | .inl x => X.full.C.summandCoeff x.val
  | .inr ⟨i, x⟩ => (X.sub i).C.summandCoeff x.val

/-- Relative Weyl order times the endoscopic weight inside that Levi. -/
def weight (W : L.WeylOrders) : Q.Term → ℂ
  | .inl x => X.full.C.summandWeight x.val
  | .inr ⟨i, x⟩ => W.ratio i * (X.sub i).C.summandWeight x.val

/-- Integral at the extra places after transfer. -/
def integral : Q.Term → ℂ
  | .inl x => X.full.I.stableUnramifiedOrbital X.unit (X.full.factors x).2
  | .inr ⟨i, x⟩ => (X.sub i).transferredIntegral (X.r i) ((X.sub i).factors x).2

/-- Transfer and induction at the original places. -/
def image : Q.Term → A.D.U p
  | .inl x => A.transferImage (A.projectΓ p) (X.full.factors x).1
  | .inr ⟨i, x⟩ => (L.levi i).indΔ ((X.sub i).factors x).1 p

/-- Stability of the source, before applying its endoscopic image. -/
def StableSource : Q.Term → Prop
  | .inl x => X.full.StableSource x
  | .inr ⟨i, x⟩ => (X.sub i).StableSource x

/-- Occurrence in the residual part of the corresponding Levi. -/
def Distinguished : Q.Term → Prop
  | .inl x => x.val.isRight
  | .inr ⟨_, x⟩ => x.val.isRight

theorem stableSource_of_comparison (hrec : CoefficientRecursionStatement.{u,v,w,r})
    (hEll : X.full.EllipticInputs ∧ ∀ i, (X.sub i).EllipticInputs)
    (hU : X.full.C.UnipotentComparison ∧ ∀ i, (X.sub i).C.UnipotentComparison) :
    ∀ x, Q.StableSource x := by
  rintro (x | ⟨i, x⟩)
  · exact X.full.stableSource_of_comparison hEll.1.1 hrec hU.1 Q.full_unip x
  · exact (X.sub i).stableSource_of_comparison (hEll.2 i).1 hrec (hU.2 i) (Q.sub_unip i) x

/-- The entire ordinary block written with one term per elliptic product occurrence. -/
theorem block_eq_products [Fintype L.Index] (W : L.WeylOrders) (hp : A.ζ.IsUnipotentPart A.V p)
    (hEll : X.full.EllipticInputs ∧ ∀ i, (X.sub i).EllipticInputs)
    (hprod : X.full.ProductLaws Q.full ∧ ∀ i, (X.sub i).ProductLaws (Q.sub i)) :
    X.block W p = ∑ x : Q.Term, (Q.weight W x * Q.coeff x * Q.integral x) • Q.image x := by
  rw [X.block_eq_contract W hEll p hp Q, Fintype.sum_sum_type, Fintype.sum_sigma,
    finsum_eq_sum_of_fintype, X.full.contract_eq_products hprod.1]
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    rw [X.full.transferredIntegral_unit]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [(X.sub i).contract_eq_products (hprod.2 i), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [weight, coeff, integral, image, ← mul_smul, mul_assoc]
    rfl

end OrbitalLevis.Level.IdentityParts
end Langlands.Stabilization.Geometric
