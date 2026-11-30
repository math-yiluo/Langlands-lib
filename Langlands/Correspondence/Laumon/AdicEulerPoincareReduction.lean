import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.AdicEulerPoincareInputs

/-!
# The reduction of the ℓ-adic Grothendieck–Ogg–Shafarevich formula

This module proves `Langlands.Henniart.Laumon.AdicEulerPoincareReductionStatement`: the finite
coefficient formula, the local terms, the local terms of an extension by zero, the finite
coefficient model of a lisse sheaf and the localization on a curve imply the ℓ-adic
Grothendieck–Ogg–Shafarevich formula of Laumon 1987, Théorème (2.2.1.2), p. 156.

* `lisseEulerPoincare_of_inputs`: the formula for a lisse sheaf on a nonempty open, from the
  finite coefficient formula applied to a finite coefficient model.
* `complexEulerPoincare_of_inputs`: the formula for a constructible complex on a proper curve.
  Choose a nonempty open on which all cohomology sheaves are lisse, decompose the Euler
  characteristic along it, apply the lisse case to each extension by zero and regroup the finite
  sums.
* `adicEulerPoincareReduction`: the reduction statement.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- A sum over the points satisfying a predicate with finitely many solutions is the sum over the
finite set of solutions. -/
private lemma finsum_pred_eq_sum {α M : Type*} [AddCommMonoid M] {p : α → Prop}
    (h : {a | p a}.Finite) (f : α → M) :
    ∑ᶠ (a : α) (_ : p a), f a = ∑ a ∈ h.toFinset, f a :=
  finsum_mem_eq_finite_toFinset_sum f h

/-- The bookkeeping identity of the proof of the formula for complexes. -/
private lemma regroup {ι κ : Type*} (I : Finset ι) (S : Finset κ) (ε ρ : ι → ℝ)
    (sw : ι → κ → ℝ) (d r : κ → ℝ) (A : ℝ) :
    ∑ i ∈ I, ε i * (ρ i * (A - ∑ z ∈ S, d z) - ∑ z ∈ S, d z * sw i z) + ∑ z ∈ S, d z * r z =
      (∑ i ∈ I, ε i * ρ i) * A -
        ∑ z ∈ S, d z * ((∑ i ∈ I, ε i * ρ i) + ∑ i ∈ I, ε i * sw i z - r z) := by
  have h1 : ∑ i ∈ I, ε i * ∑ z ∈ S, d z * sw i z = ∑ z ∈ S, d z * ∑ i ∈ I, ε i * sw i z := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : ∑ i ∈ I, ε i * (ρ i * (A - ∑ z ∈ S, d z) - ∑ z ∈ S, d z * sw i z) =
      (∑ i ∈ I, ε i * ρ i) * A - (∑ i ∈ I, ε i * ρ i) * ∑ z ∈ S, d z -
        ∑ i ∈ I, ε i * ∑ z ∈ S, d z * sw i z := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h3 : ∑ z ∈ S, d z * ((∑ i ∈ I, ε i * ρ i) + ∑ i ∈ I, ε i * sw i z - r z) =
      (∑ i ∈ I, ε i * ρ i) * ∑ z ∈ S, d z + ∑ z ∈ S, d z * ∑ i ∈ I, ε i * sw i z -
        ∑ z ∈ S, d z * r z := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [h2, h3, h1]
  ring

set_option synthInstance.maxHeartbeats 400000 in
/-- **The formula for a lisse sheaf from its finite coefficient model.** -/
theorem lisseEulerPoincare_of_inputs (hT : TorsionEulerPoincareStatement.{u})
    (hM : LisseTorsionModelStatement.{u})
    (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [IsIntegral X.left] (U : X.left.Opens) [Nonempty U] (F : ProEtale.LisseSheaf ℓ U) :
    (compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F) : ℝ) =
        (lisseRank ℓ U F : ℝ) * compactEulerCharacteristic k ℓ (openOver X U)
            (𝟙_ (Dᵇc((openOver X U).left)⟦Profinite.padicAlgClRingObj ℓ⟧)) -
          ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
            (X.hom.degreeOver z.1 : ℝ) * lissePointSwan X.left ℓ U F z := by
  obtain ⟨hmodel, hunit⟩ := hM k ℓ X U
  obtain ⟨Λ, hfield, hfin, hchar, F₀, hF₀, hrank, hχ, hswan⟩ := hmodel F
  have hne : ringChar Λ ≠ ringChar k := by
    rw [hchar]
    exact fun h => (Fact.out : ringChar k ≠ ℓ) h.symm
  obtain ⟨-, -, -, hformula⟩ := hT k X U Λ hne F₀
  have hpt : ∀ z : X.left, torsionPointSwan Λ U F₀ z = lissePointSwan X.left ℓ U F z := by
    intro z
    unfold torsionPointSwan lissePointSwan
    split_ifs with h
    · exact hswan z h.some
    · rfl
  rw [← hχ, ← hrank, ← hunit Λ hchar, hformula]
  simp only [hpt]

set_option synthInstance.maxHeartbeats 400000 in
/-- **The formula for a constructible complex on a proper curve.** -/
theorem complexEulerPoincare_of_inputs (hT : TorsionEulerPoincareStatement.{u})
    (hL : LocalTermsStatement.{u}) (hZ : ZeroExtensionLocalTermsStatement.{u})
    (hM : LisseTorsionModelStatement.{u})
    (hC : CurveLocalizationEulerCharacteristicStatement.{u})
    (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [IsIntegral X.left] (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (compactEulerCharacteristic k ℓ X K : ℝ) =
        (genericRank ℓ X.left K : ℝ) *
            compactEulerCharacteristic k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) -
          ∑ᶠ z : X.left.finitePoints, (X.hom.degreeOver z.1 : ℝ) * totalConductor k ℓ X K z := by
  obtain ⟨hCU, hCrank, hCK⟩ := hC k ℓ X
  obtain ⟨⟨U, hUne, hU⟩, hloc⟩ := hCK K
  have := hUne
  obtain ⟨hfinS, hunitloc⟩ := hCU U
  obtain ⟨-, hLK, -⟩ := hL k ℓ X
  obtain ⟨hgenfin, hswanfin, -, -, -, hswanU, hinU, -⟩ := hLK K
  set S : Finset X.left.finitePoints := hfinS.toFinset with hS
  set I : Finset ℤ := hgenfin.toFinset ∪ S.biUnion fun z => (hswanfin z.1).toFinset with hI
  set A : ℝ := (compactEulerCharacteristic k ℓ X
    (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) : ℝ) with hA
  -- The Euler characteristic of the open.
  have hd : (compactEulerCharacteristic k ℓ (openOver X U)
      (𝟙_ (Dᵇc((openOver X U).left)⟦Profinite.padicAlgClRingObj ℓ⟧)) : ℝ) =
        A - ∑ z ∈ S, (X.hom.degreeOver z.1 : ℝ) := by
    have h := congrArg (Int.cast : ℤ → ℝ) hunitloc
    rw [finsum_pred_eq_sum hfinS] at h
    push_cast at h
    rw [hA, h]
    ring
  -- The Euler characteristic of each extension by zero.
  have hΦ : ∀ i : ℤ, (compactEulerCharacteristic k ℓ X
      (zeroExtendedLisse k ℓ X U ⟨_, hU i⟩) : ℝ) =
        (Module.finrank (PadicAlgCl ℓ)
            (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i)) : ℝ) *
          (A - ∑ z ∈ S, (X.hom.degreeOver z.1 : ℝ)) -
        ∑ z ∈ S, (X.hom.degreeOver z.1 : ℝ) *
          sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K i) z := by
    intro i
    rw [(hZ k ℓ X U ⟨_, hU i⟩).2.2.2, lisseEulerPoincare_of_inputs hT hM k ℓ X U,
      finsum_pred_eq_sum hfinS, hd]
    have hr : lisseRank ℓ U ⟨_, hU i⟩ = Module.finrank (PadicAlgCl ℓ)
        (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i)) :=
      hCrank (curveCohomologySheaf ℓ X.left K i) U
    rw [hr]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hswanU i U (hU i) z.1]
  -- Outside `I` the cohomology sheaves have rank zero and no Swan conductor on `S`.
  have hρI : ∀ i ∉ I, Module.finrank (PadicAlgCl ℓ)
      (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i)) = 0 := by
    intro i hi
    by_contra h
    exact hi (Finset.mem_union_left _ (hgenfin.mem_toFinset.mpr h))
  have hswI : ∀ i ∉ I, ∀ z ∈ S, sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K i) z = 0 := by
    intro i hi z hz
    by_contra h
    exact hi (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨z, hz, (hswanfin z.1).mem_toFinset.mpr h⟩))
  have hsuppχ : Function.support (fun i : ℤ ↦ (i.negOnePow : ℤ) *
      compactEulerCharacteristic k ℓ X (zeroExtendedLisse k ℓ X U ⟨_, hU i⟩)) ⊆ ↑I := by
    intro i hi
    by_contra hiI
    apply hi
    have h0 : (compactEulerCharacteristic k ℓ X
        (zeroExtendedLisse k ℓ X U ⟨_, hU i⟩) : ℝ) = 0 := by
      rw [hΦ i, hρI i hiI]
      simp only [Nat.cast_zero, zero_mul, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun z hz => by rw [hswI i hiI z hz, mul_zero]
    simp only [Int.cast_eq_zero.mp h0, mul_zero]
  have hloc' := hloc U hU
  rw [finsum_eq_sum_of_support_subset _ hsuppχ, finsum_pred_eq_sum hfinS, ← hS] at hloc'
  -- The generic rank and the Swan terms as finite sums.
  have hgen : genericRank ℓ X.left K = ∑ i ∈ I, (i.negOnePow : ℤ) *
      (Module.finrank (PadicAlgCl ℓ)
        (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i)) : ℤ) := by
    unfold genericRank
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra hiI
    apply hi
    simp only [hρI i hiI, Nat.cast_zero, mul_zero]
  have hsz : ∀ z ∈ S, localSwanTerm X.left ℓ K z.1 = ∑ i ∈ I, (i.negOnePow : ℝ) *
      sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K i) z.1 := by
    intro z hz
    unfold localSwanTerm
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra hiI
    apply hi
    simp only [hswI i hiI z hz, mul_zero]
  -- Only the points outside `U` contribute to the conductor sum.
  have hcond : ∑ᶠ z : X.left.finitePoints, (X.hom.degreeOver z.1 : ℝ) * totalConductor k ℓ X K z =
      ∑ z ∈ S, (X.hom.degreeOver z.1 : ℝ) * totalConductor k ℓ X K z := by
    apply finsum_eq_sum_of_support_subset
    intro z hz
    by_contra hzS
    apply hz
    have hzU : z.1 ∈ U := by
      by_contra h
      exact hzS (hfinS.mem_toFinset.mpr h)
    obtain ⟨h1, h2⟩ := hinU U hU z hzU
    simp only [totalConductor, h1, h2, add_zero, sub_self, mul_zero]
  rw [hcond]
  have e1 : ∑ i ∈ I, ((i.negOnePow : ℤ) : ℝ) *
      (compactEulerCharacteristic k ℓ X (zeroExtendedLisse k ℓ X U ⟨_, hU i⟩) : ℝ) =
      ∑ i ∈ I, ((i.negOnePow : ℤ) : ℝ) *
        ((Module.finrank (PadicAlgCl ℓ)
            (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i)) : ℝ) *
          (A - ∑ z ∈ S, (X.hom.degreeOver z.1 : ℝ)) -
        ∑ z ∈ S, (X.hom.degreeOver z.1 : ℝ) *
          sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K i) z) :=
    Finset.sum_congr rfl fun i _ => by rw [hΦ i]
  have e2 : ∑ z ∈ S, (X.hom.degreeOver z.1 : ℝ) * totalConductor k ℓ X K z =
      ∑ z ∈ S, (X.hom.degreeOver z.1 : ℝ) *
        ((∑ i ∈ I, ((i.negOnePow : ℤ) : ℝ) * (Module.finrank (PadicAlgCl ℓ)
            (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i)) : ℝ)) +
          ∑ i ∈ I, (i.negOnePow : ℝ) *
            sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K i) z.1 -
          (stalkRank k ℓ X K z : ℝ)) :=
    Finset.sum_congr rfl fun z hz => by
      rw [show totalConductor k ℓ X K z = (genericRank ℓ X.left K : ℝ) +
          localSwanTerm X.left ℓ K z - (stalkRank k ℓ X K z : ℝ) from rfl, hgen, hsz z hz]
      push_cast
      ring
  have key := regroup I S (fun i ↦ ((i.negOnePow : ℤ) : ℝ))
    (fun i ↦ (Module.finrank (PadicAlgCl ℓ)
      (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i)) : ℝ))
    (fun i z ↦ sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K i) z.1)
    (fun z ↦ (X.hom.degreeOver z.1 : ℝ)) (fun z ↦ (stalkRank k ℓ X K z : ℝ)) A
  rw [hloc', hgen]
  push_cast
  rw [e1, e2]
  exact key

/-- **The reduction of the ℓ-adic Grothendieck–Ogg–Shafarevich formula**: the five inputs imply
`AdicEulerPoincareStatement`. -/
theorem adicEulerPoincareReduction : AdicEulerPoincareReductionStatement.{u} := by
  intro hT hL hZ hM hC k _ _ ℓ _ _ X _ _ _
  exact ⟨fun U _ F => lisseEulerPoincare_of_inputs hT hM k ℓ X U F,
    fun K => complexEulerPoincare_of_inputs hT hL hZ hM hC k ℓ X K⟩

end Langlands.Henniart.Laumon
