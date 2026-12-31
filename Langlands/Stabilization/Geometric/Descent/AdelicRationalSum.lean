import Langlands.Stabilization.Geometric.Descent.AdelicRationalFibre
import Langlands.Stabilization.Geometric.Descent.MassLabel

/-! # Regrouping finite rational descent sums by adelic conjugacy -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {c : χ.SS S}

namespace RationalFibre

/-- Adelic classes actually attained by the rational localization fibre. -/
abbrev AdelicImage (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character} (c : χ.SS S) :=
  ↥(Set.range (adelicClass (q := q) (c := c)))

/-- Class in the image of adelic localization. -/
def adelicIndex (d : RationalFibre q c) : AdelicImage q c := ⟨d.adelicClass, d, rfl⟩

/-- The inner sum over a single adelic class. -/
def adelicRow (f : RationalFibre q c → ℂ) (a : AdelicImage q c) : ℂ :=
  ∑ᶠ e : {e : RationalFibre q c // e.adelicIndex = a}, f e.val

variable {f : RationalFibre q c → ℂ}

/-- Any rational anchor for the class gives this same inner sum. -/
theorem adelicRow_eq (f : RationalFibre q c → ℂ) {a : AdelicImage q c}
    (d : RationalFibre q c) (hd : d.adelicClass = a.val) :
    adelicRow f a = ∑ᶠ z, f (d.adelicBlockEquiv z).val := by
  let e : d.AdelicBlock ≃ {e : RationalFibre q c // e.adelicIndex = a} :=
    Equiv.subtypeEquivRight fun x => by rw [Subtype.ext_iff, ← hd]; rfl
  exact (finsum_comp_equiv (d.adelicBlockEquiv.trans e) (f := fun x => f x.val)).symm

theorem adelicRow_anchor (f : RationalFibre q c → ℂ) (a : AdelicImage q c) :
    adelicRow f a = ∑ᶠ z, f (a.property.choose.adelicBlockEquiv z).val :=
  adelicRow_eq f _ a.property.choose_spec

theorem support_adelicRow (hf : (Function.support f).Finite) :
    (Function.support (adelicRow f)).Finite := by
  apply (hf.image adelicIndex).subset
  intro a ha
  by_contra hn
  apply ha
  exact finsum_eq_zero_of_forall_eq_zero fun e => by_contra fun h => hn ⟨e.val, h, e.property⟩

theorem support_adelicBlock (hf : (Function.support f).Finite) (d : RationalFibre q c) :
    (Function.support fun z => f (d.adelicBlockEquiv z).val).Finite :=
  hf.preimage (Subtype.val_injective.comp d.adelicBlockEquiv.injective).injOn

/-- Regroup finitely supported rational terms, allowing arbitrarily many zero terms. -/
theorem sum_adelicRow (hf : (Function.support f).Finite) :
    (∑ᶠ d, f d) = ∑ᶠ a, adelicRow f a := by
  have hs := (summable_of_hasFiniteSupport hf).hasSum.tsum_fiberwise adelicIndex
  rw [← tsum_eq_finsum (L := SummationFilter.unconditional _) hf, ← hs.tsum_eq,
    ← tsum_eq_finsum (L := SummationFilter.unconditional _) (support_adelicRow hf)]
  apply tsum_congr
  intro a
  have h : (Function.support fun e : {e : RationalFibre q c // e.adelicIndex = a} => f e.val).Finite :=
    hf.preimage Subtype.val_injective.injOn
  exact tsum_eq_finsum h

/-- The descent sum grouped by adelic classes, for any chosen rational representatives. -/
theorem rationalDescentSum_adelic (K : ∀ j, Levels (Q.component j).G)
    (b : ∀ d : RationalFibre q c, (Q.component d.val.1).points)
    (g : RationalFibre q c → ℂ)
    (hf : (Function.support fun d => fibreWeight q c K b d * g d).Finite) :
    rationalDescentSum q c K b g = ∑ᶠ a, adelicRow (fun d => fibreWeight q c K b d * g d) a :=
  sum_adelicRow hf

end RationalFibre

namespace MeasuredOrbit.MassLabel

open RationalFibre SimultaneousClass

variable {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{u,v,w,r} A} {P : CoefficientSystem.{u,v,w,r} F} {W : P.Resolved}
    {B : W.RawFamilies}
    {h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases}
    (O : MassLabel B h e)

/-- Elliptic coefficients as sums of rational masses within adelic classes. -/
theorem adelic_sum : C.aEll e = ∑ᶠ a, adelicRow O.values a :=
  O.expansion.choose_spec.2.2.trans
    ((sum_fibreSum O.expansion.choose_spec.2.1).trans (sum_adelicRow O.support))

/-- Substitution of a row formula at one anchor in each adelic class. -/
theorem adelic_sum_of_eq (r : AdelicImage q (A.semisimple e) → ℂ)
    (hr : ∀ a, ∃ d : RationalFibre q (A.semisimple e), d.adelicClass = a.val ∧
      r a = ∑ᶠ z, O.values (d.adelicBlockEquiv z).val) :
    (Function.support r).Finite ∧ C.aEll e = ∑ᶠ a, r a := by
  have he : r = adelicRow O.values := by
    funext a
    obtain ⟨d, hd, hsum⟩ := hr a
    exact hsum.trans (adelicRow_eq _ d hd).symm
  rw [he]
  exact ⟨support_adelicRow O.support, O.adelic_sum⟩

end MeasuredOrbit.MassLabel
end Langlands.Stabilization.Geometric.Descent
