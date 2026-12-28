import Langlands.Endoscopy.Weighted.FrobeniusCosets
import Mathlib.Topology.Algebra.RestrictedProduct.Basic
import Langlands.Ngo.Counting.CompletedLangProof
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuationProof
import Langlands.GroupScheme.IntegralModel.IntegralPointAutomorphisms

/-! # Integral Lang equations for restricted products -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Filter
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- An integral subgroup on which the Lang equation is soluble. -/
structure LangSubgroup (G : Type v) [Group G] where
  integral : Subgroup G
  frob : G →* G
  stable : ∀ g ∈ integral, frob g ∈ integral
  lang : ∀ a ∈ integral, ∃ b ∈ integral, a * frob b = b

namespace LangSubgroup
section Exact
variable {G : Type v} [Group G] (S : LangSubgroup G)

/-- The fixed part of the integral subgroup. -/
def fixed : Subgroup G where
  carrier := {g | g ∈ S.integral ∧ S.frob g = g}
  one_mem' := ⟨S.integral.one_mem, map_one _⟩
  mul_mem' {x y} hx hy := ⟨S.integral.mul_mem hx.1 hy.1, by rw [map_mul, hx.2, hy.2]⟩
  inv_mem' {x} hx := ⟨S.integral.inv_mem hx.1, by rw [map_inv, hx.2]⟩

theorem fixed_le : S.fixed ≤ S.integral := fun _ h => h.1

variable {J : Type u} [CommGroup J] (A : FrobeniusCentralizer J)
  (e : J →* G) (he : Function.Injective e) (hf : ∀ t, S.frob (e t) = e (A.frob t))

/-- Cosets by fixed integral points for an equivariant centralizer embedding. -/
def cosets : A.Cosets G where
  F := S.frob
  ι := e
  inj := he
  compat := hf
  K := S.fixed
  fixed h := h.2

/-- Twisted fixed points modulo the integral subgroup have unique exact lifts
modulo the fixed integral subgroup. -/
theorem exact_lift (a : J) (g : G)
    (hg : (QuotientGroup.mk g : G ⧸ S.integral) = QuotientGroup.mk (e a * S.frob g)) :
    ∃! x : G ⧸ S.fixed, (S.cosets A e he hf).Fix a x ∧
      Subgroup.quotientMapOfLE S.fixed_le x = QuotientGroup.mk g :=
  (S.cosets A e he hf).existsUnique_exact S.fixed_le (fun _ hu h => ⟨hu, h⟩) S.lang a g hg
end Exact

section Product
variable {V : Type w} {G : V → Type v} [∀ i, Group (G i)] (S : ∀ i, LangSubgroup (G i))

/-- Restricted product taken with respect to the integral subgroups. -/
abbrev Adeles := RestrictedProduct G (fun i => (S i).integral) cofinite

/-- Componentwise Frobenius with the full integral product. -/
def restricted : LangSubgroup (Adeles S) where
  integral := {
    carrier := {g | ∀ i, g i ∈ (S i).integral}
    one_mem' := fun i => (S i).integral.one_mem
    mul_mem' := fun hx hy i => (S i).integral.mul_mem (hx i) (hy i)
    inv_mem' := fun hx i => (S i).integral.inv_mem (hx i) }
  frob := {
    toFun := fun g => RestrictedProduct.mk (fun i => (S i).frob (g i))
      (g.property.mono fun i hi => (S i).stable _ hi)
    map_one' := RestrictedProduct.ext _ _ fun i => map_one (S i).frob
    map_mul' := fun x y => RestrictedProduct.ext _ _ fun i => map_mul (S i).frob (x i) (y i) }
  stable := fun g hg i => (S i).stable (g i) (hg i)
  lang := by
    intro a ha
    choose b hb he using fun i => (S i).lang (a i) (ha i)
    exact ⟨RestrictedProduct.mk b (Eventually.of_forall hb), hb, RestrictedProduct.ext _ _ he⟩

@[simp] theorem restricted_frob (g : Adeles S) (i : V) :
    (restricted S).frob g i = (S i).frob (g i) := rfl

theorem mem_restricted_fixed (g : Adeles S) :
    g ∈ (restricted S).fixed ↔ ∀ i, g i ∈ (S i).fixed := by
  constructor
  · exact fun h i => ⟨h.1 i, congrArg (fun x : Adeles S => x i) h.2⟩
  · exact fun h => ⟨fun i => (h i).1, RestrictedProduct.ext _ _ fun i => (h i).2⟩
end Product

section Completed
open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel BaseChange.Unitary

variable {F : Type u} [Field F] [ValuativeRel F] {H : GroupScheme (Spec (CommRingCat.of F))}

private def overValued (M : IntegralModel ↥𝒪[F] F H)
    (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
    (τ : Gal(L/F)) (hτ : ∀ z : L,
      τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (hl : ∀ a ∈ (M.baseChangeValued L).integralPoints,
      ∃ b ∈ (M.baseChangeValued L).integralPoints, a * rationalConjugate F L H τ b = b) :
    LangSubgroup (rationalPoints (baseChanged F L H)) where
  integral := (M.baseChangeValued L).integralPoints
  frob := (rationalConjugate F L H τ).toMonoidHom
  stable := by
    let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
      constructor
      intro x y
      change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
        ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
      simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
    intro g hg
    exact (M.mem_baseChange_integralPoints_rationalConjugate_iff ↥𝒪[L] L τ hτ g).mpr hg
  lang := hl

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Integral model points over the completed unramified field with the action
of a lift of geometric Frobenius. -/
def completed (M : IntegralModel ↥𝒪[F] F H) [Smooth M.group.X.hom]
    [ConnectedSpace (integralSpecialFibre F M.group).X.left]
    (Fr : Gal(SeparableClosure F/F))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F]) :
    LangSubgroup (rationalPoints (baseChanged F (CompletedField F) H)) :=
  overValued M (CompletedField F) (completedFieldAut F (Fr.restrictNormal (inertiaFixedField F)))
    (completedFieldAut_integer F _) ((Ngo.Counting.completedLang F Fr hFr).2 M 1 Nat.one_pos)
end Completed
end LangSubgroup
end Langlands.Endoscopy.Weighted
