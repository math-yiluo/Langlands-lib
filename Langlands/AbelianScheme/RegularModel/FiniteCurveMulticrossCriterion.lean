import Langlands.AbelianScheme.CurveBranchResiduesBaseChange
import Langlands.AbelianScheme.CurveCompletedBranchModel
import Langlands.AbelianScheme.RegularModel.MulticrossCompletionCriterion
import Langlands.AlgebraicGeometry.FlatConductor
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.TensorProduct.Finite
import WeilConjectures.RingTheory.RegularLocalDimOneIffNormal

/-! # The multicross criterion for a finite extension of curve rings -/

universe u

open IsLocalRing Langlands.AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace Langlands.AbelianScheme

variable {k A B : Type u} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [IsNoetherianRing A] [Module.Finite A B]

private theorem exists_conductor_nonzero_at_branches (p : PrimeSpectrum A)
    (hQ : Module.support A (finiteExtensionQuotient A B) ⊆ {p})
    (hdvr : ∀ q : p.asIdeal.primesOver B, ∃ _ : IsDomain (Localization.AtPrime q.val),
      IsDiscreteValuationRing (Localization.AtPrime q.val)) :
    ∃ a : A, (∀ q : p.asIdeal.primesOver B,
      algebraMap B (Localization.AtPrime q.val) (algebraMap A B a) ≠ 0) ∧
      ∀ b : B, ∃ d : A, algebraMap A B d = algebraMap A B a * b := by
  let Q := p.asIdeal.primesOver B
  haveI : Finite Q := (Algebra.QuasiFinite.finite_primesOver (S := B) p.asIdeal).to_subtype
  let p₀ (q : Q) := RingHom.ker (algebraMap B (Localization.AtPrime q.val))
  have hprime (q : Q) : (p₀ q).IsPrime := by
    obtain ⟨h, -⟩ := hdvr q
    haveI : IsDomain (Localization.AtPrime q.val) := h
    exact RingHom.ker_isPrime _
  let P (q : Q) : PrimeSpectrum A := ⟨(p₀ q).under A, by
    haveI := hprime q
    exact Ideal.comap_isPrime _ _⟩
  have hp (q : Q) : P q ≠ p := by
    haveI := hprime q
    obtain ⟨h, hd⟩ := hdvr q
    let L := Localization.AtPrime q.val
    letI : IsDomain L := h
    letI : IsDiscreteValuationRing L := hd
    have hle : p₀ q ≤ q.val := by
      rw [← IsLocalization.AtPrime.under_maximalIdeal L q.val]
      exact Ideal.ker_le_comap _
    have hne : p₀ q ≠ q.val := by
      intro he
      apply IsDiscreteValuationRing.not_a_field L
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q.val L]
      exact (congrArg (fun I : Ideal B ↦ I.map (algebraMap B L)) he).symm.trans
        (RingHom.map_ker _)
    have hlt : (p₀ q).under A < p.asIdeal := by
      rw [Ideal.LiesOver.over (p := p.asIdeal) (P := q.val)]
      exact Ideal.IsIntegral.under_lt_under (lt_of_le_of_ne hle hne)
    exact fun h ↦ hlt.ne (congrArg PrimeSpectrum.asIdeal h)
  obtain ⟨a, ha, hcond⟩ := exists_conductor_avoiding_primes A B p hQ P hp
  exact ⟨a, fun q hzero ↦ ha q (RingHom.mem_ker.mpr hzero), hcond⟩

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal residue condition is equivalent to the completed multicross condition
at a nonregular rational point with a finite extension by smooth branches. -/
theorem completed_multicross_iff_diagonalResidues (p : PrimeSpectrum A)
    (ε : A →ₐ[k] k) (hε : RingHom.ker ε.toRingHom = p.asIdeal)
    (ρ : p.asIdeal.primesOver B → B →ₐ[k] k)
    (hρ : ∀ q, RingHom.ker (ρ q).toRingHom = q.val)
    (hρA : ∀ q a, ρ q (algebraMap A B a) = ε a)
    (hB : Function.Injective (algebraMap A B)) [Nonempty (p.asIdeal.primesOver B)]
    (hs : Module.support A (finiteExtensionQuotient A B) ⊆ {p})
    (hdvr : ∀ q : p.asIdeal.primesOver B, ∃ _ : IsDomain (Localization.AtPrime q.val),
      IsDiscreteValuationRing (Localization.AtPrime q.val))
    (hC : ¬ IsRegularLocalRing (primeLocalCompletion A p)) :
    (∀ b ∈ diagonalResidueSubalgebra ρ, ∃ a : A, algebraMap A B a = b) ↔
      ∃ s : ℕ, 2 ≤ s ∧ Nonempty (primeLocalCompletion A p ≃ₐ[k] multicrossRing k s) := by
  let L := Localization.AtPrime p.asIdeal
  let C := primeLocalCompletion A p
  let D := C ⊗[A] B
  letI : Module.Flat A C := Module.Flat.trans A L C
  let Q := p.asIdeal.primesOver B
  haveI : Finite Q := (Algebra.QuasiFinite.finite_primesOver (S := B) p.asIdeal).to_subtype
  letI : Fintype Q := Fintype.ofFinite Q
  let r := Fintype.card Q
  let I := Fintype.equivFin Q
  let P := Fin r → PowerSeries k
  obtain ⟨E₀, hE₁, hE₂, hEne⟩ := exists_primeLocalCompletion_branchModel p ε hε ρ hρ hdvr
  let E : D ≃ₐ[k] P := E₀.trans (AlgEquiv.piCongrLeft' k (fun _ : Q ↦ PowerSeries k) I)
  let j : C →ₐ[k] D := (Algebra.ofId C D).restrictScalars k
  let f := E.toAlgHom.comp j
  have hf : Function.Injective f := E.injective.comp (injective_algebraMap_tensorProduct_of_flat hB)
  let cc : PowerSeries k →ₐ[k] k := { PowerSeries.constantCoeff with commutes' := fun _ ↦ rfl }
  let ρD (q : Q) := cc.comp ((Pi.evalAlgHom k (fun _ : Q ↦ PowerSeries k) q).comp E₀.toAlgHom)
  have hdiag (c : C) (i j : Fin r) :
      PowerSeries.constantCoeff (f c i) = PowerSeries.constantCoeff (f c j) := by
    change ρD (I.symm i) (algebraMap C D c) = ρD (I.symm j) (algebraMap C D c)
    exact (hE₂ _ c).trans (hE₂ _ c).symm
  have hEval (b : D) (q : Q) : PowerSeries.constantCoeff (E b (I q)) = ρD q b := by
    change ρD (I.symm (I q)) b = ρD q b
    rw [Equiv.symm_apply_apply]
  constructor
  · intro hA
    have hD := diagonalResidues_in_range_tensorProduct ε
      (completionRationalEvaluation (localizationRationalEvaluation ε p.asIdeal hε)) ρ ρD
      (ker_rationalEvaluation_primeLocalCompletion p ε hε) hρA hE₁ hE₂ hA
    have hpre (b : P) (hb : ∀ i j, PowerSeries.constantCoeff (b i) =
        PowerSeries.constantCoeff (b j)) : ∃ c : C, f c = b := by
      have hm : E.symm b ∈ diagonalResidueSubalgebra ρD := by
        intro q q'
        rw [← hEval, ← hEval, AlgEquiv.apply_symm_apply]
        exact hb (I q) (I q')
      obtain ⟨c, hc⟩ := hD _ hm
      exact ⟨c, (congrArg E hc).trans (E.apply_symm_apply b)⟩
    have hr : 2 ≤ r := by
      by_contra hn
      have hpos : 0 < r := Fintype.card_pos
      have h₁ : r = 1 := by omega
      haveI : Unique (Fin r) := by
        rw [h₁]
        infer_instance
      let e := AlgEquiv.ofBijective f ⟨hf, fun b ↦ hpre b (fun i j ↦ by rw [Subsingleton.elim i j])⟩
      let e' := AlgEquiv.funUnique k (Fin r) (PowerSeries k)
      haveI : IsRegularLocalRing (PowerSeries k) :=
        (IsRegularLocalRing.iff_isDomain_and_isIntegrallyClosed_of_dim_one _
          (IsDiscreteValuationRing.ringKrullDim_eq_one _)).mpr ⟨inferInstance, inferInstance⟩
      exact hC (.of_ringEquiv (e.trans e').symm.toRingEquiv)
    exact ⟨r, hr, ⟨algEquivMulticrossRingOfDiagonalImage f hf hdiag hpre⟩⟩
  · rintro ⟨s, -, ⟨e⟩⟩
    obtain ⟨a, ha, hcond⟩ := exists_conductor_nonzero_at_branches p hs hdvr
    letI : Algebra C P := f.toRingHom.toAlgebra
    haveI : IsScalarTower k C P := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
    let E' : D ≃ₐ[C] P := { E.toRingEquiv with commutes' := fun _ ↦ rfl }
    haveI : Module.Finite C P := Module.Finite.of_surjective E'.toLinearMap E'.surjective
    have hcond' (b : P) : ∃ c : C, algebraMap C P c = algebraMap C P (algebraMap A C a) * b := by
      obtain ⟨c, hc⟩ := conductor_algebraMap_tensorProduct (C := C) a hcond (E.symm b)
      refine ⟨c, ?_⟩
      change E (algebraMap C D c) = E (algebraMap C D (algebraMap A C a)) * b
      rw [hc, ← IsScalarTower.algebraMap_apply A C D, map_mul, AlgEquiv.apply_symm_apply]
    have ha' (i : Fin r) : algebraMap C P (algebraMap A C a) i ≠ 0 := by
      change E₀ (algebraMap C D (algebraMap A C a)) (I.symm i) ≠ 0
      rw [← IsScalarTower.algebraMap_apply A C D, Algebra.TensorProduct.algebraMap_apply']
      exact hEne (I.symm i) (algebraMap A B a) (ha _)
    have hreg : algebraMap C P (algebraMap A C a) ∈ nonZeroDivisors P :=
      mem_nonZeroDivisors_iff_right.mpr (fun z hz ↦ by
        funext i
        exact (mul_eq_zero.mp (congrFun hz i)).resolve_right (ha' i))
    apply diagonalResidues_in_range_of_tensorProduct ρ ρD hE₁
      (mem_range_of_one_tmul_mem_range_primeLocalCompletion A B p hs)
    intro b hb
    have hb' (i j : Fin r) : PowerSeries.constantCoeff (E b i) = PowerSeries.constantCoeff (E b j) :=
      hb (I.symm i) (I.symm j)
    obtain ⟨c, hc⟩ := diagonalImage_of_algEquivMulticrossRing e hf (algebraMap A C a)
      hcond' hreg (E b) hb'
    exact ⟨c, E.injective hc⟩

end Langlands.AbelianScheme
