import Langlands.Shimura.Unitary.DivisionStrongMultiplicityOneReductionStatement
import Langlands.Algebra.CentralSimpleScalarExtension

/-! # Proof of the reduction of strong multiplicity one for a division algebra

The module proves `DivisionStrongMultiplicityOneReductionStatement`: strong multiplicity one for
the discrete spectrum of `GL_{r+1}` and the global Jacquet–Langlands transfer for the unit group
of a central division algebra of dimension `(r + 1)²` imply strong multiplicity one for that unit
group. The paired Markdown describes the argument. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

private local instance generalLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

/-- A ring in which every nonzero element is a unit, and which is nontrivial, is simple. -/
theorem isSimpleRing_of_isUnit {A : Type} [Ring A] [Nontrivial A]
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) : IsSimpleRing A :=
  .of_eq_bot_or_eq_top fun I => by
    rw [or_iff_not_imp_left, ← I.one_mem_iff]
    intro H
    obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr H : ⊥ < I)
    have hx0 : x ≠ 0 := hx2
    obtain ⟨u, rfl⟩ := hdiv x hx0
    simpa using I.mul_mem_left (↑u⁻¹ : A) _ hx1

/-- A central division algebra over a field has dimension `(r + 1)²` for some `r`. -/
theorem exists_finrank_eq_succ_sq {F A : Type} [Field F] [Ring A] [Nontrivial A] [Algebra F A]
    [FiniteDimensional F A] (hcentral : Algebra.IsCentral F A)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) :
    ∃ r : ℕ, Module.finrank F A = (r + 1) ^ 2 := by
  have := isSimpleRing_of_isUnit hdiv
  have hpos := Langlands.CentralSimple.reducedDegree_pos F A
  refine ⟨Langlands.CentralSimple.reducedDegree F A - 1, ?_⟩
  rw [Nat.sub_add_cancel hpos, sq]
  exact Langlands.CentralSimple.finrank_eq_reducedDegree_mul_self F A

/-- Representations `σ`, `σ'` of a group `N` are equivalent when their pullbacks along a group
isomorphism `φ : M ≃* N` are. -/
def equivOfCompMulEquiv {M N V W : Type} [Group M] [Group N] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ N V} {σ' : Representation ℂ N W}
    (φ : M ≃* N) (e : Representation.Equiv (σ.comp φ.toMonoidHom) (σ'.comp φ.toMonoidHom)) :
    Representation.Equiv σ σ' :=
  Representation.Equiv.mk e.toLinearEquiv fun g => by
    have h := e.isIntertwining' (φ.symm g)
    simpa using h

/-- **Proof of `DivisionStrongMultiplicityOneReductionStatement`.** -/
theorem divisionStrongMultiplicityOneReduction :
    DivisionStrongMultiplicityOneReductionStatement := by
  classical
  intro hGL hJL F A _ _ _ _ _ _ _ hcentral hdiv
  dsimp only
  intro hCST hG T T' hT hT' hbad
  obtain ⟨r, hr⟩ := exists_finrank_eq_succ_sq hcentral hdiv
  have hH := isConnectedReductive_generalLinear F (Fin (r + 1))
  obtain ⟨𝒢, h𝒢, hinj⟩ := hJL F A r hcentral hdiv hr hCST hG hH
  obtain ⟨hP, badT, hbadT⟩ := h𝒢 T hT
  obtain ⟨hP', badT', hbadT'⟩ := h𝒢 T' hT'
  obtain ⟨bad, hbad⟩ := hbad
  refine hinj T T' hT hT' (hGL F r hCST hH (𝒢 T) (𝒢 T') hP hP' ⟨bad ∪ badT ∪ badT', ?_⟩)
  intro p hp
  simp only [Finset.mem_union, not_or] at hp
  obtain ⟨⟨hpbad, hpT⟩, hpT'⟩ := hp
  obtain ⟨X, X', τ, τ', hτ, hτ', ⟨eτ⟩⟩ := hbad p hpbad
  obtain ⟨⟨s⟩, hsT⟩ := hbadT p hpT
  obtain ⟨Y, σ, hσ, ⟨eσ⟩⟩ := hsT s X τ hτ
  obtain ⟨Y', σ', hσ', ⟨eσ'⟩⟩ := (hbadT' p hpT').2 s X' τ' hτ'
  exact ⟨Y, Y', σ, σ', hσ, hσ',
    ⟨equivOfCompMulEquiv (divisionSplitChart p s) (eσ.trans (eτ.trans eσ'.symm))⟩⟩

end Langlands.Shimura.HarrisClozel
