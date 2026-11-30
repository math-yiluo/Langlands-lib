import Langlands.Correspondence.Laumon.KummerLevelSpecial
import Langlands.Correspondence.Laumon.TameCoverSurjectivity
import Langlands.Correspondence.Laumon.TameInertiaProof
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Katz's theorem for the henselian end, reduced to two inputs

`SpecialCoverEquivalenceStatement` (Katz 1986, Main Theorem (1.4.1), p. 76, in the henselian
form of Laumon 1987, (2.2.2), p. 156) asserts that, for a finite field `k` and an end `e`,
restriction to the punctured end trait is an equivalence from special covers of `𝔾_m` to finite
étale covers of the punctured end. This module proves that it follows from two statements
(`SpecialCoverEquivalenceReduction`, `specialCoverEquivalence_of_cofinality_of_galoisLift`):

* `GeometricTameKummerCofinalityStatement`: over an algebraically closed field the Kummer covers
  of `𝔾_m` of exponent prime to the characteristic are connected and tame at `0` and at `∞`, and
  every connected cover tame at `0` and at `∞` is isomorphic to one of them;
* `LaurentKummerGaloisLiftStatement`: for a finite separable extension `k'` of the constants and
  `n ≥ 1` not zero in `k'`, an automorphism over the end field of the algebraic closure of its
  separable closure that fixes the elements mapped to `k'` and to `u` by an embedding into the
  algebraic closure of `k'((u))` extending `endKummerMap k k' n` is induced by an automorphism
  of that algebraic closure over `k'((u))`.

The module does not prove these two statements. The step proved here is
`WildLevelComparisonStatement` from `TamePuncturedLineEquivalenceStatement` and the second
statement (`wildLevelComparison_of_tame_of_galoisLift`): for a cover `X` tame at `0` and at `∞`
one finds a Kummer and constant-extension cover `𝔾_m,k' → 𝔾_m,k` above which `X` is trivialized
at the end (`exists_kummerConstant_level`), and applies the comparisons above such a cover of
`Langlands.Correspondence.Laumon.KummerLevelImage` and
`Langlands.Correspondence.Laumon.KummerLevelSpecial`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory Langlands.CategoryTheory.Galois
  Polynomial

namespace Langlands.Henniart.Laumon

open Scheme.FiniteEtale

/-- **A finite extension of a finite field containing given algebraic elements.** Let `k` be a
finite field, `κ : k → L` a homomorphism to a field and `C` a finite set of elements of `L`
integral over `k`. There is a finite separable extension `k'` of `k` such that every element of
`C` is a value of every homomorphism `k' → L` extending `κ`. -/
theorem exists_finite_extension_forall_mem_range (k : Type u) [Field k] [Finite k] {L : Type u}
    [Field L] (κ : k →+* L) (C : Finset L) (hC : ∀ x ∈ C, κ.IsIntegralElem x) :
    ∃ (k' : Type u) (_ : Field k') (_ : Algebra k k') (_ : Module.Finite k k')
      (_ : Algebra.IsSeparable k k'),
      ∀ c : k' →+* L, c.comp (algebraMap k k') = κ → ∀ x ∈ C, ∃ x' : k', c x' = x := by
  let _ : Algebra k L := κ.toAlgebra
  have hfin : FiniteDimensional k (IntermediateField.adjoin k (C : Set L)) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => hC x hx)
  have : Finite (IntermediateField.adjoin k (C : Set L)) := Module.finite_of_finite k
  have hgal : IsGalois k (IntermediateField.adjoin k (C : Set L)) := inferInstance
  refine ⟨IntermediateField.adjoin k (C : Set L), inferInstance, inferInstance, hfin,
    inferInstance, fun c hc x hx => ?_⟩
  let cA : IntermediateField.adjoin k (C : Set L) →ₐ[k] L :=
    { c with commutes' := fun r => RingHom.congr_fun hc r }
  have hxE : x ∈ cA.fieldRange := by
    rw [AlgHom.fieldRange_of_normal cA]
    exact IntermediateField.subset_adjoin k _ hx
  obtain ⟨x', hx'⟩ := hxE
  exact ⟨x', hx'⟩

/-- Let `M ≥ 1` be prime to the characteristic of the field `k` and `a` a unit of `Ω̄` with
`a ^ (-ε M) = t ^ ε` (the unit `endPointUnit k e`), where `ε` is the coordinate exponent of the
end `e`. There is an `M`-th
root `ϖ` of the uniformizer `t` in the separable generic closure `Ω` that is fixed by every
element of the Galois group of the end field whose extension to `Ω̄` fixes `a`. -/
theorem exists_root_endUniformizer_of_zpow_eq (k : Type u) [Field k] (e : FourierEnd) {M : ℕ}
    (hM : M ≠ 0) (hMp : ¬ ringChar k ∣ M) {a : (AlgebraicClosure (endGenericClosure k))ˣ}
    (ha : a ^ (-e.coordinateExponent * M) = endPointUnit k e) :
    ∃ ϖ : endGenericClosure k,
      ϖ ^ M = algebraMap (endField k) (endGenericClosure k)
        ((endUniformizer k .zero : endRing k) : endField k) ∧
      ∀ σ : Gal(endGenericClosure k/endField k),
        fieldGaloisLift (endField k) (endGenericClosure k) σ
          (a : AlgebraicClosure (endGenericClosure k)) = a → σ ϖ = ϖ := by
  have hιinj : Function.Injective (endClosureInclusion k) := (endClosureInclusion k).injective
  obtain ⟨ϖ', -, hϖ'⟩ := exists_mem_endTameField_of_zpow_eq (k := k) (e := e) hM hMp ha
  have hL : endClosureInclusion k (ϖ' ^ M) =
      ((endPointUnit k e : (AlgebraicClosure (endGenericClosure k))ˣ) :
        AlgebraicClosure (endGenericClosure k)) := by
    rw [map_pow, hϖ', ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ha]
  have hR : endClosureInclusion k (algebraMap (endField k) (endGenericClosure k)
      (((endUniformizer k .zero : endRing k) : endField k) ^ e.coordinateExponent)) =
      ((endPointUnit k e : (AlgebraicClosure (endGenericClosure k))ˣ) :
        AlgebraicClosure (endGenericClosure k)) :=
    (RingHom.congr_fun (algebraMap_algebraicClosure_eq (endField k) (endGenericClosure k))
      _).symm
  have hϖ'M : ϖ' ^ M = algebraMap (endField k) (endGenericClosure k)
      (((endUniformizer k .zero : endRing k) : endField k) ^ e.coordinateExponent) :=
    hιinj (hL.trans hR.symm)
  have hεε : e.coordinateExponent * e.coordinateExponent = 1 := by cases e <;> rfl
  refine ⟨ϖ' ^ e.coordinateExponent, ?_, fun σ hfa => ?_⟩
  · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hϖ'M,
      ← map_zpow₀ (algebraMap (endField k) (endGenericClosure k)), ← zpow_mul, hεε, zpow_one]
  · have hσϖ' : σ ϖ' = ϖ' := by
      apply hιinj
      rw [endClosureInclusion, ← fieldGaloisLift_algebraMap]
      refine (congrArg _ hϖ').trans ?_
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hfa]
      exact ((Units.val_zpow_eq_zpow_val _ _).symm.trans hϖ'.symm)
    rw [map_zpow₀, hσϖ']

section Level

variable (k : Type u) [Field k] [Finite k] (e : FourierEnd)

/-- **A Kummer and constant-extension level above a tame cover.** Let `k` be a finite field,
`e` an end and `X` a finite étale cover of `𝔾_m,k` tame at `0` and at `∞`. There are a finite
separable extension `k'` of `k` and an integer `n ≥ 1`, not zero in `k'`, such that every element
`σ` of the Galois group of the end field whose local monodromy at `e` fixes a point of the fibre
of `kummerConstantCover k k' n e` has local monodromy acting trivially on the fibre of `X`. -/
theorem exists_kummerConstant_level (X : (gmOpen k : Scheme.{u}).FiniteEtale)
    (hX0 : IsTameCoverAt k .zero X) (hXi : IsTameCoverAt k .infinity X) :
    ∃ (k' : Type u) (_ : Field k') (_ : Algebra k k') (_ : Module.Finite k k')
      (_ : Algebra.IsSeparable k k') (n : ℕ) (_ : NeZero n) (_ : NeZero (n : k')),
      ∀ (z : (fiber (gmEndPoint k e)).obj (kummerConstantCover k k' n e))
        (σ : Gal(endGenericClosure k/endField k)), gmLocalMonodromy k e σ • z = z →
          gmLocalMonodromy k e σ ∈ fiberKernel (fiber (gmEndPoint k e)) X := by
  classical
  have hXe := ((isTameCoverAt_zero_and_infinity_iff k e X).mp ⟨hX0, hXi⟩).1
  have hS : IsOpen (((fiberKernel (fiber (gmEndPoint k e)) X).comap (gmLocalMonodromy k e) :
      Subgroup Gal(endGenericClosure k/endField k)) : Set Gal(endGenericClosure k/endField k)) :=
    (isOpen_fiberKernel (fiber (gmEndPoint k e)) X).preimage (gmLocalMonodromy_continuous k e)
  obtain ⟨M, hM, hMp, -, C, hC, hGC⟩ := exists_tame_exponent_of_endWildInertia_le k _ hS
    (fun σ hσ => (mem_fiberKernel_iff _).mpr fun x => hXe σ hσ x)
  have hint : ∀ x ∈ C.image (endClosureInclusion k), (endPointConstantHom k).IsIntegralElem x := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    have halg : x₀ ∈ endConstants k := hC hx₀
    let _ := endClosureConstantAlgebra k
    have h1 : IsIntegral k x₀ :=
      ((mem_algebraicClosure_iff (F := k) (E := endGenericClosure k)).mp halg).isIntegral
    obtain ⟨p, hp, hpx⟩ := h1
    refine ⟨p, hp, ?_⟩
    rw [endPointConstantHom_eq, ← Polynomial.hom_eval₂]
    exact (congrArg (endClosureInclusion k) hpx).trans (map_zero _)
  obtain ⟨k', _, _, _, _, hk'⟩ := exists_finite_extension_forall_mem_range k
    (endPointConstantHom k) (C.image (endClosureInclusion k)) hint
  have hM0 : NeZero M := ⟨hM.ne'⟩
  have hMk' : NeZero (M : k') := ⟨by
    rw [← map_natCast (algebraMap k k')]
    exact (_root_.map_ne_zero _).mpr
      (fun h => hMp ((CharP.cast_eq_zero_iff k (ringChar k) M).mp h))⟩
  refine ⟨k', inferInstance, inferInstance, inferInstance, inferInstance, M, hM0, hMk',
    fun z σ hσ => ?_⟩
  obtain ⟨c, a, hz, hc, ha⟩ := exists_eq_gmSpecHom_of_fiber z
  obtain ⟨hfc, hfa⟩ := (gmLocalMonodromy_smul_eq_self_iff σ z hz).mp hσ
  have hιinj : Function.Injective (endClosureInclusion k) := (endClosureInclusion k).injective
  -- `σ` fixes the constants in `C`
  have hfixC : ∀ c₀ ∈ C, σ c₀ = c₀ := by
    intro c₀ hc₀
    obtain ⟨x', hx'⟩ := hk' c hc _ (Finset.mem_image_of_mem _ hc₀)
    apply hιinj
    rw [endClosureInclusion, ← fieldGaloisLift_algebraMap]
    exact (congrArg _ hx'.symm).trans ((hfc x').trans hx')
  obtain ⟨ϖ, hϖM, hϖσ⟩ := exists_root_endUniformizer_of_zpow_eq k e hM.ne' hMp ha
  exact hGC ϖ hϖM σ hfixC (hϖσ σ hfa)

end Level

section AtLevel

variable (k : Type u) [Field k] [Finite k] (e : FourierEnd) (k' : Type u) [Field k']
  [Algebra k k'] (n : ℕ) [NeZero n] [NeZero (n : k')] [Module.Finite k k']
  [Algebra.IsSeparable k k']

/-- **The comparison above a tame level, given a Kummer and constant-extension level.** Assume
`LaurentKummerGaloisLiftStatement` and the second and fourth clauses of
`TamePuncturedLineEquivalenceStatement` for the finite field `k` and the end `e`. Let `X` be a
cover of `𝔾_m,k` tame at `0` and at `∞`, `k'` a finite separable extension of `k` and `n ≥ 1` an
integer not zero in `k'` such that every `σ` whose local monodromy at `e` fixes a point of the
fibre of `kummerConstantCover k k' n e` has local monodromy acting trivially on the fibre of
`X`. Then the two clauses of `WildLevelComparisonStatement` hold for `k`, `e` and `X`. -/
theorem wildLevelComparison_of_level (hLift : LaurentKummerGaloisLiftStatement.{u})
    (hT2 : ∀ g : Aut (fiber (gmEndPoint k e)), ∃ σ,
      g⁻¹ * gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e)
        (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E))
    (hT4 : ∀ g ∈ gmGeometricSubgroup k (gmEndPoint k e),
      ∃ σ ∈ (endUnramifiedField k).fixingSubgroup,
        g⁻¹ * gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e)
          (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E))
    (X : (gmOpen k : Scheme.{u}).FiniteEtale) (hX0 : IsTameCoverAt k .zero X)
    (hXi : IsTameCoverAt k .infinity X)
    (hLev : ∀ (z : (fiber (gmEndPoint k e)).obj (kummerConstantCover k k' n e))
      (σ : Gal(endGenericClosure k/endField k)), gmLocalMonodromy k e σ • z = z →
        gmLocalMonodromy k e σ ∈ fiberKernel (fiber (gmEndPoint k e)) X) :
    (∀ E : (gmOpen k : Scheme.{u}).FiniteEtale, IsTameCoverAt k e.opposite E →
      (∀ g ∈ fiberKernel (fiber (gmEndPoint k e)) X, ∃ m : ℕ,
        g ^ (ringChar k) ^ m ∈ fiberKernel (fiber (gmEndPoint k e)) E) →
      ∀ g ∈ fiberKernel (fiber (gmEndPoint k e)) X,
        ∃ σ : Gal(endGenericClosure k/endField k),
          g⁻¹ * gmLocalMonodromy k e σ ∈ fiberKernel (fiber (gmEndPoint k e)) E) ∧
    ∀ D : (puncturedEnd k e).FiniteEtale,
      (∀ σ : Gal(endGenericClosure k/endField k),
        gmLocalMonodromy k e σ ∈ fiberKernel (fiber (gmEndPoint k e)) X →
          ∃ m : ℕ, fieldGaloisToAut (endField k) (endGenericClosure k) σ ^ (ringChar k) ^ m ∈
            fiberKernel (fiber (fieldGeometricPoint (endField k) (endGenericClosure k))) D) →
      ∃ E : (gmOpen k : Scheme.{u}).FiniteEtale,
        specialCover k e E ∧ ∀ σ : Gal(endGenericClosure k/endField k),
          gmLocalMonodromy k e σ ∈ fiberKernel (fiber (gmEndPoint k e)) E →
            fieldGaloisToAut (endField k) (endGenericClosure k) σ ∈
              fiberKernel (fiber (fieldGeometricPoint (endField k) (endGenericClosure k))) D := by
  have hs := laurentPoint_comp_laurentLoc_comp_kummerConstantMap k k' n e
  obtain ⟨z₀, hz₀, -⟩ := existsUnique_specMap_comp_left (endClosureLaurentMap k k' n)
    (gmEndPoint k e) (kummerConstantCover k k' n e)
    (fiberMk _ (kummerConstantCover k k' n e) (laurentPoint k' ≫ laurentLoc k') hs)
  have htaut : (tautologicalPoint (kummerConstantMap k k' n e)
      (laurentPoint k' ≫ laurentLoc k')).left =
      Spec.map (CommRingCat.ofHom (endClosureLaurentMap k k' n)) ≫ z₀.left := hz₀.symm
  have hPq : IsTameCoverAt k .zero (kummerConstantCover k k' n e) ∧
      IsTameCoverAt k .infinity (kummerConstantCover k k' n e) :=
    ⟨isTameCoverAt_kummerConstantCover .zero, isTameCoverAt_kummerConstantCover .infinity⟩
  -- the stabilizer of `z₀` acts trivially on the fibre of `X`
  have hstab : ∀ g : Aut (fiber (gmEndPoint k e)), g • z₀ = z₀ →
      g ∈ fiberKernel (fiber (gmEndPoint k e)) X := by
    intro g hg
    obtain ⟨σ, hσ⟩ := hT2 g
    have hν0 : (g⁻¹ * gmLocalMonodromy k e σ) • z₀ = z₀ :=
      hσ (kummerConstantCover k k' n e) hPq z₀
    have hρ : gmLocalMonodromy k e σ • z₀ = z₀ :=
      (congrArg (· • z₀) (mul_inv_cancel_left g (gmLocalMonodromy k e σ))).symm.trans
        ((mul_smul g (g⁻¹ * gmLocalMonodromy k e σ) z₀).trans
          ((congrArg (g • ·) hν0).trans hg))
    have h1 := hLev z₀ σ hρ
    have h2 : g⁻¹ * gmLocalMonodromy k e σ ∈ fiberKernel (fiber (gmEndPoint k e)) X :=
      (mem_fiberKernel_iff _).mpr fun x => hσ X ⟨hX0, hXi⟩ x
    have h3 := Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ h2)
    rwa [show gmLocalMonodromy k e σ * (g⁻¹ * gmLocalMonodromy k e σ)⁻¹ = g by group] at h3
  refine ⟨fun E hEt hE g _ => ?_, fun D hDX => ?_⟩
  · have hp : HasPGroupMonodromy (ringChar k) (laurentPoint k' ≫ laurentLoc k')
        ((Scheme.FiniteEtale.pullback (kummerConstantMap k k' n e)).obj E) := by
      rw [hasPGroupMonodromy_iff]
      intro h
      obtain ⟨r, hr⟩ := ActRel.exists_left (endClosureLaurentMap k k' n) (gmEndPoint k e) hs
        (pullbackPathHom (kummerConstantMap k k' n e) (laurentPoint k' ≫ laurentLoc k') h)
      have hrz : r • z₀ = z₀ :=
        (hr.smul_eq_self_iff hs (kummerConstantCover k k' n e) z₀ _ htaut).mp
          (pullbackPathHom_smul_tautologicalPoint (kummerConstantMap k k' n e) _ h)
      obtain ⟨m, hm⟩ := hE r (hstab r hrz)
      refine ⟨m, ?_⟩
      rw [mem_fiberKernel_pullback_iff, map_pow]
      exact ((hr.pow _).mem_fiberKernel_iff hs E).mp hm
    obtain ⟨σ₁, hσ₁⟩ := hT2 g
    have hμz : (g⁻¹ * gmLocalMonodromy k e σ₁)⁻¹ • z₀ = z₀ :=
      (Subgroup.inv_mem _ hσ₁) (kummerConstantCover k k' n e) hPq z₀
    obtain ⟨μ', hμ'⟩ := ActRel.exists_right (endClosureLaurentMap k k' n) (gmEndPoint k e) hs
      (g⁻¹ * gmLocalMonodromy k e σ₁)⁻¹
    have hμ't := (hμ'.smul_eq_self_iff hs (kummerConstantCover k k' n e) z₀ _ htaut).mpr hμz
    obtain ⟨h, rfl⟩ := stabilizer_tautologicalPoint_le_range (kummerConstantMap k k' n e)
      (laurentPoint k' ≫ laurentLoc k') (MulAction.mem_stabilizer_iff.mpr hμ't)
    obtain ⟨σ₂, hσ₂⟩ := exists_gmLocalMonodromy_of_actRel_pullbackPathHom k k' n e E hEt hp h
    have h3 := hσ₂ _ hμ'
    refine ⟨σ₁ * σ₂, ?_⟩
    rw [inv_inv] at h3
    rwa [map_mul, ← mul_assoc]
  · refine exists_specialCover_of_hasPGroupMonodromy_pullback k k' n e hLift hT4 D ?_
    rw [hasPGroupMonodromy_iff]
    intro g
    obtain ⟨σ, hσ⟩ := exists_actRel_fieldGaloisToAut_pullbackPathHom k k' n g
    have hrel := actRel_gmLocalMonodromy_of_actRel_fieldGaloisToAut k k' n e σ g hσ
    have hρz : gmLocalMonodromy k e σ • z₀ = z₀ :=
      (hrel.smul_eq_self_iff hs (kummerConstantCover k k' n e) z₀ _ htaut).mp
        (pullbackPathHom_smul_tautologicalPoint (kummerConstantMap k k' n e) _ _)
    obtain ⟨m, hm⟩ := hDX σ (hLev z₀ σ hρz)
    refine ⟨m, ?_⟩
    rw [mem_fiberKernel_pullback_iff, map_pow]
    exact ((hσ.pow _).mem_fiberKernel_iff (laurentPoint_comp_specMap_endKummerMap k k' n) D).mp hm

end AtLevel

/-- **The comparison above a tame level.** `TamePuncturedLineEquivalenceStatement` and
`LaurentKummerGaloisLiftStatement` imply `WildLevelComparisonStatement`. -/
theorem wildLevelComparison_of_tame_of_galoisLift
    (hT : TamePuncturedLineEquivalenceStatement.{u})
    (hLift : LaurentKummerGaloisLiftStatement.{u}) : WildLevelComparisonStatement.{u} := by
  intro k _ _ e X hX0 hXi
  obtain ⟨-, hT2, -, hT4⟩ := hT k e
  obtain ⟨k', _, _, _, _, n, _, _, hLev⟩ := exists_kummerConstant_level k e X hX0 hXi
  exact wildLevelComparison_of_level k e k' n hLift hT2 hT4 X hX0 hXi hLev

/-- **Katz's theorem for the henselian end, reduced to two inputs.** The geometric cofinality of
the Kummer covers (`GeometricTameKummerCofinalityStatement`) and the lifting of automorphisms
along a Kummer and constant extension of the end field (`LaurentKummerGaloisLiftStatement`)
imply, for every finite field `k` and every end `e`, the equivalence between special covers of
`𝔾_m` relative to `e` and finite étale covers of the punctured end trait
(`SpecialCoverEquivalenceStatement`: Katz 1986, Main Theorem (1.4.1), p. 76, in the henselian
form of Laumon 1987, (2.2.2), p. 156). -/
def SpecialCoverEquivalenceReduction : Prop :=
  GeometricTameKummerCofinalityStatement.{u} → LaurentKummerGaloisLiftStatement.{u} →
    SpecialCoverEquivalenceStatement.{u}

/-- Proof of `SpecialCoverEquivalenceReduction`: the tame comparison follows from the cofinality
statement by `tamePuncturedLineEquivalence_of_cofinality_of_localTameInertia` and
`localTameInertiaQuotient`, the comparison above a tame level from
`wildLevelComparison_of_tame_of_galoisLift`, and the two give the equivalence by
`specialCoverMonodromy_of_wildLevelComparison` and `specialCoverEquivalence_of_monodromy`. -/
theorem specialCoverEquivalence_of_cofinality_of_galoisLift :
    SpecialCoverEquivalenceReduction.{u} := by
  intro hcof hLift
  have hT := tamePuncturedLineEquivalence_of_cofinality_of_localTameInertia hcof
    localTameInertiaQuotient
  exact specialCoverEquivalence_of_monodromy
    (specialCoverMonodromy_of_wildLevelComparison hT
      (wildLevelComparison_of_tame_of_galoisLift hT hLift))

end Langlands.Henniart.Laumon
