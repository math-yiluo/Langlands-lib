import Langlands.Automorphic.Unramified.IsobaricPairedCuspidalPresentations
import Langlands.Automorphic.ContragredientSphericalSpectrum
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeEquivarianceProof

/-! # Weak base change of the supplied families of contragredients -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uF uE uP uQ

namespace Langlands.Automorphic.Unramified.PairedCuspidalPresentation

open Filter Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Unramified
open scoped NumberField

/-- The same set of places with each nonzero Satake eigenvalue inverted. -/
private def inverseSpectrum {I : Type*} {n : ℕ} (s : SpectralSystem I n) : SpectralSystem I n :=
  ⟨s.exceptional, fun v hv => (s.eigenvalues v hv).map Inv.inv⟩

private theorem inverseSpectrum_respects_euler {I : Type*} {n m : ℕ}
    {s : SpectralSystem I n} {t : SpectralSystem I m} (h : s.SameEulerPolynomials t) :
    (inverseSpectrum s).SameEulerPolynomials (inverseSpectrum t) := by
  filter_upwards [h] with v hv
  intro hs ht
  have hEuler := hv hs ht
  have hrank : n = m := by
    simpa using congrArg Polynomial.natDegree hEuler
  subst m
  exact congrArg (fun a : Eigenvalues n => Eigenvalues.eulerPolynomial (a.map Inv.inv))
    (Eigenvalues.eulerPolynomial_injective hEuler)

section OverField

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

private theorem inverseSpectrum_finiteSum (k : ℕ) {r : Fin k → ℕ}
    (X : (i : Fin k) → PairedCuspidalPresentation.{uF, uP} F (r i)) :
    (SpectralSystem.finiteSum fun i => (X i).Pd.spectralSystem).SameEulerPolynomials
      (inverseSpectrum (SpectralSystem.finiteSum fun i => (X i).P.spectralSystem)) := by
  refine Eventually.of_forall fun v hD hA => ?_
  apply congrArg Eigenvalues.eulerPolynomial
  apply Sym.ext
  change (∑ i, ((X i).Pd.spectralSystem.eigenvalues v
    (SpectralSystem.not_mem_exceptional _ v hD i) : Multiset ℂˣ)) =
    (∑ i, ((X i).P.spectralSystem.eigenvalues v
      (SpectralSystem.not_mem_exceptional _ v hA i) : Multiset ℂˣ)).map Inv.inv
  rw [show (∑ i, ((X i).P.spectralSystem.eigenvalues v
      (SpectralSystem.not_mem_exceptional _ v hA i) : Multiset ℂˣ)).map Inv.inv =
      ∑ i, (((X i).P.spectralSystem.eigenvalues v
        (SpectralSystem.not_mem_exceptional _ v hA i) : Multiset ℂˣ).map Inv.inv) from
        map_sum (Multiset.mapAddMonoidHom Inv.inv) _ Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Subtype.val ((X i).T.eigenvalues_eq_map_inv_of_isContragredientOf
    (X i).Td (X i).P (X i).Pd (X i).duality v
    (SpectralSystem.not_mem_exceptional _ v hA i) (SpectralSystem.not_mem_exceptional _ v hD i))

private theorem rank_dualClassData {k : ℕ} {r : Fin k → ℕ}
    (X : (i : Fin k) → PairedCuspidalPresentation.{uF, uP} F (r i)) :
    (classData X).rank = (classData fun i => (X i).dual).rank :=
  (rank_classData X).trans (rank_classData (fun i => (X i).dual)).symm

private theorem dual_hasSpectralSystem {k : ℕ} {r : Fin k → ℕ}
    (X : (i : Fin k) → PairedCuspidalPresentation.{uF, uP} F (r i))
    {D : IsobaricData F} {s : SpectralSystem (FinitePlace F) D.rank}
    (hs : (SpectralSystem.finiteSum fun i => (X i).P.spectralSystem).SameEulerPolynomials s)
    (hr : D.rank = (classData fun i => (X i).dual).rank) :
    (classData fun i => (X i).dual).HasSpectralSystem.{uF, uP} (hr ▸ inverseSpectrum s) := by
  refine ⟨k, fun i => (X i).dual.constituent, rfl, fun i => (X i).Pd.spectralSystem,
    fun i => ⟨(X i).Td, (X i).Pd, rfl, rfl⟩, ?_⟩
  exact (inverseSpectrum_finiteSum k X).trans
    ((inverseSpectrum_respects_euler hs).trans
      (SpectralSystem.sameEulerPolynomials_eqRec hr (inverseSpectrum s)))

end OverField

section WeakBaseChange

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]

omit [NumberField F] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)] in
private theorem inverseSpectrum_isArithmeticWeakBaseChange {n : ℕ}
    {s : SpectralSystem (FinitePlace F) n} {t : SpectralSystem (FinitePlace E) n}
    (hbc : t.IsArithmeticWeakBaseChangeOf s) :
    (inverseSpectrum t).IsArithmeticWeakBaseChangeOf (inverseSpectrum s) := by
  filter_upwards [hbc] with v hv
  obtain ⟨hs, ht, hram, hpow⟩ := hv
  refine ⟨hs, ht, hram, fun w => ?_⟩
  change (t.eigenvalues w.1 (ht w)).map Inv.inv =
    Eigenvalues.power ((s.eigenvalues v hs).map Inv.inv) (w.1.asIdeal.inertiaDeg (𝓞 F))
  rw [hpow w]
  simp only [Eigenvalues.power, Sym.map_map, Function.comp_def, inv_pow]

omit [NumberField F] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)] in
private theorem isArithmeticWeakBaseChangeOf_cast {a b : ℕ} (h : a = b)
    {s : SpectralSystem (FinitePlace F) a} {t : SpectralSystem (FinitePlace E) a}
    (hst : t.IsArithmeticWeakBaseChangeOf s) :
    (h ▸ t : SpectralSystem (FinitePlace E) b).IsArithmeticWeakBaseChangeOf
      (h ▸ s : SpectralSystem (FinitePlace F) b) := by
  subst h
  exact hst

private theorem inverseSpectrum_cast {I : Type*} {a b a' b' : ℕ}
    (hr : a = b) (ha : a = a') (hb : b = b') (t : SpectralSystem I a) :
    ((ha.symm.trans (hr.trans hb)) ▸ (ha ▸ inverseSpectrum t) : SpectralSystem I b') =
      (hb ▸ inverseSpectrum (hr ▸ t)) := by
  subst b
  subst a'
  subst b'
  rfl

/-- The given contragredient families inherit the arithmetic weak base change.
    Both originally attached systems can be taken from the weak transfer witness. -/
theorem dualFamily_isWeakBaseChangeOf {k l : ℕ} {r : Fin k → ℕ} {t : Fin l → ℕ}
    (X : (i : Fin k) → PairedCuspidalPresentation.{uF, uP} F (r i))
    (Y : (j : Fin l) → PairedCuspidalPresentation.{uE, uQ} E (t j))
    {A : IsobaricData F} {C : IsobaricData E}
    (hX : classData X = A) (hY : classData Y = C) (hr : C.rank = A.rank)
    (s : SpectralSystem (FinitePlace F) A.rank) (z : SpectralSystem (FinitePlace E) C.rank)
    (hs : (SpectralSystem.finiteSum fun i => (X i).P.spectralSystem).SameEulerPolynomials s)
    (hz : (SpectralSystem.finiteSum fun j => (Y j).P.spectralSystem).SameEulerPolynomials z)
    (hbc : (hr ▸ z : SpectralSystem (FinitePlace E) A.rank).IsArithmeticWeakBaseChangeOf s) :
    (classData fun j => (Y j).dual).IsWeakBaseChangeOf.{uF, uE, uP, uQ}
      (classData fun i => (X i).dual) := by
  have hF := (congrArg IsobaricData.rank hX).symm.trans (rank_dualClassData X)
  have hE := (congrArg IsobaricData.rank hY).symm.trans (rank_dualClassData Y)
  let hr' := hE.symm.trans (hr.trans hF)
  refine ⟨hr', hF ▸ inverseSpectrum s, hE ▸ inverseSpectrum z,
    dual_hasSpectralSystem X hs hF, dual_hasSpectralSystem Y hz hE, ?_⟩
  rw [inverseSpectrum_cast hr hE hF z]
  have h := inverseSpectrum_isArithmeticWeakBaseChange hbc
  generalize inverseSpectrum (hr ▸ z : SpectralSystem (FinitePlace E) A.rank) = z' at h ⊢
  generalize inverseSpectrum s = s' at h ⊢
  exact isArithmeticWeakBaseChangeOf_cast hF h

end WeakBaseChange

end Langlands.Automorphic.Unramified.PairedCuspidalPresentation
