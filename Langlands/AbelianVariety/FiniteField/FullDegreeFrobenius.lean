import Langlands.AbelianVariety.FiniteField.FrobeniusWeilProof
import Langlands.AbelianVariety.FiniteField.TateSplitSurjectivity
import Langlands.AbelianVariety.FiniteField.RationalTateInjective
import Langlands.LinearAlgebra.MonogenicEmbeddingConjugacy
import Mathlib.NumberTheory.NumberField.Basic

/-! # Frobenius in a full-degree action by the ring of integers -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Module Polynomial
open scoped TensorProduct nonZeroDivisors
open Langlands.AbelianScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.AbelianVariety

open scoped IsMulCommutative in
private theorem extendOrderHom {L D : Type*} [Field L] [NumberField L] [Ring D] [Algebra ℚ D]
    (f : 𝓞 L →+* D) : ∃ i : L →ₐ[ℚ] D, ∀ x : 𝓞 L, i x = f x := by
  let B := Algebra.adjoin ℚ (Set.range f)
  let : IsMulCommutative B := Algebra.isMulCommutative_adjoin ℚ (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    exact (Commute.all x y).map f)
  let u : 𝓞 L →+* B := f.codRestrict B (fun x => Algebra.subset_adjoin ⟨x, rfl⟩)
  have hu : ∀ a : Algebra.algebraMapSubmonoid (𝓞 L) ℤ⁰, IsUnit (u a) := by
    rintro ⟨a, z, hz, rfl⟩
    have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hz)
    simpa using hz'.isUnit.map (algebraMap ℚ B)
  let v : L →+* B := IsLocalization.lift (S := L) (P := B) (M := Algebra.algebraMapSubmonoid (𝓞 L) ℤ⁰) (g := u) hu
  refine ⟨B.val.comp v.toRatAlgHom, fun x => ?_⟩
  exact congrArg Subtype.val (IsLocalization.lift_eq (S := L) (P := B) (M := Algebra.algebraMapSubmonoid (𝓞 L) ℤ⁰) (g := u) hu x)

private theorem matching_le {F : Type*} [Field F] {p : F[X]} (hp : p.Separable) :
    matchingRootPairs p p ≤ p.natDegree := by
  classical
  have hn := Polynomial.nodup_roots hp
  let t : Finset F := ⟨p.roots, hn⟩
  have h : ((t ×ˢ t).filter fun z => z.1 = z.2).card ≤ t.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro z hz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    · intro a ha b hb he
      exact Prod.ext he ((Finset.mem_filter.mp ha).2.symm.trans (he.trans (Finset.mem_filter.mp hb).2))
  exact h.trans (Polynomial.card_roots' p)

private theorem intertwiner_bound {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (a : Module.End F V) (ha : a.charpoly.Separable) :
    finrank F (linearIntertwiners a a) ≤ finrank F V := by
  let K := AlgebraicClosure F
  have hs : (a.baseChange K).charpoly.Separable := by
    rw [LinearMap.charpoly_baseChange]
    exact ha.map
  have hsemi : Module.End.IsSemisimple (a.baseChange K) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hs.squarefree
      (LinearMap.aeval_self_charpoly _)
  calc
    _ = finrank K (linearIntertwiners (a.baseChange K) (a.baseChange K)) := by
      rw [← (extendLinearIntertwiners K a a).finrank_eq, Module.finrank_baseChange]
    _ ≤ (a.baseChange K).charpoly.natDegree := by
      rw [finrank_linearIntertwiners_eq_matchingRootPairs _ _ hsemi hsemi]
      exact matching_le hs
    _ = _ := by rw [LinearMap.charpoly_natDegree, Module.finrank_baseChange]

private theorem central_mem_field {L D F V : Type*} [Field L] [NumberField L]
    [Ring D] [Algebra ℚ D] [Nontrivial D] [Module.Finite ℚ D]
    [Field F] [Algebra ℚ F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    (i : L →ₐ[ℚ] D) (ρ : F ⊗[ℚ] D →ₐ[F] Module.End F V) (hρ : Function.Injective ρ)
    (hd : finrank ℚ L = finrank F V) (z : Subalgebra.center ℚ D) :
    ∃ x, i x = z.val := by
  classical
  obtain ⟨x, hx⟩ := Field.exists_primitive_element ℚ L
  have hx' : Algebra.adjoin ℚ {x} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic x), hx]
    rfl
  let j := Algebra.TensorProduct.map (AlgHom.id F F) i
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := F) i.toLinearMap i.injective
  let a := ρ (1 ⊗ₜ[ℚ] i x)
  have hs : a.charpoly.Separable := by
    let b := Module.finBasis F V
    let e := LinearMap.toMatrixAlgEquiv b
    have he := charpoly_tmul_eq_map_minpoly hx' hd (e.toAlgHom.comp (ρ.comp j))
      (e.injective.comp (hρ.comp hj))
    rw [← LinearMap.charpoly_toMatrix a b, show (LinearMap.toMatrix b b a).charpoly = _ from he]
    exact Polynomial.Separable.map (PerfectField.separable_iff_squarefree.mpr
      ((minpoly.isRadical ℚ x).squarefree (minpoly.ne_zero_of_finite ℚ x)))
  let C := (Subalgebra.centralizer ℚ ({i x} : Set D)).toSubmodule
  let t := C.subtype.baseChange F
  have ht : Function.Injective t :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := F) C.subtype C.subtype_injective
  have hle : LinearMap.range (ρ.toLinearMap.comp t) ≤ linearIntertwiners a a := by
    rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul c y =>
      change ρ (c ⊗ₜ[ℚ] (y.val : D)) ∈ _
      have hc : Commute (i x) y.val := (Subalgebra.mem_centralizer_iff ℚ).mp y.property _ rfl
      have hc' : Commute (1 ⊗ₜ[ℚ] i x : F ⊗[ℚ] D) (c ⊗ₜ[ℚ] y.val) := by
        change _ * _ = _ * _
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, hc.eq]
      exact mem_linearIntertwiners_iff.mpr fun v => LinearMap.congr_fun (hc'.map ρ).eq.symm v
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
  have hdim : finrank ℚ C ≤ finrank ℚ L := by
    rw [hd, ← Module.finrank_baseChange (R := F) (M' := C),
      (LinearEquiv.ofInjective (ρ.toLinearMap.comp t) (hρ.comp ht)).finrank_eq]
    exact (Submodule.finrank_mono hle).trans (intertwiner_bound a hs)
  have heq : LinearMap.range i.toLinearMap = C := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨y, rfl⟩
      apply (Subalgebra.mem_centralizer_iff ℚ).mpr
      rintro _ rfl
      exact ((Commute.all x y).map i).eq
    · rwa [← (LinearEquiv.ofInjective i.toLinearMap i.injective).finrank_eq]
  change z.val ∈ LinearMap.range i.toLinearMap
  rw [heq]
  exact (Subalgebra.mem_centralizer_iff ℚ).mpr fun y _ => Subalgebra.mem_center_iff.mp z.property y

variable {k : Type} [Field k]

private theorem tateEnd_injective (A : AbelianScheme (Spec (.of k))) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) : Function.Injective (extendRationalTateEndAction A ℓ) := by
  let e := CategoryTheory.End.linearEquiv (R := ℚ) (X := Rationalization.of A)
  let t := e.toLinearMap.baseChange ℚ_[ℓ]
  have ht : Function.Injective t :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ]) e.toLinearMap e.injective
  let T := Scheme.specAlgebraicClosure k
  have he : ∀ w, Tate.PrimeAdic.extendRationalTateHomMapAt A A ℓ T (t w) = extendRationalTateEndAction A ℓ w := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul c y => rfl
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  intro x y h
  apply ht
  apply extendRationalTateHomMapAt_injective A A ℓ hℓ
  rw [he, he, h]

private theorem integralEnd_injective (A : AbelianScheme (Spec (.of k))) :
    Function.Injective (endToEnd0 A) := by
  let := (homFiniteFreeField k A A).1
  intro x y h
  obtain ⟨n, hn, hxy⟩ := (Rationalization.ofHom_eq_iff_exists_zsmul_eq x.asHom y.asHom).mp
    (congrArg CategoryTheory.End.asHom h)
  exact CategoryTheory.End.ext (smul_right_injective _ hn hxy)

/-- The Frobenius over a finite field comes from every integral number field action
of degree twice the dimension. -/
theorem fullDegreeFrobenius (L : Type) [Field L] [NumberField L] (k : Type) [Field k] [Finite k]
    (g : ℕ) (A : AbelianScheme (Spec (.of k))) (α : 𝓞 L →+* AbelianScheme.End A)
    (hg : 2 * g = finrank ℚ L) (hA : A.HasRelativeDimension g) :
    ∃ (π : 𝓞 L) (i : L →ₐ[ℚ] AbelianScheme.End0 A), Function.Injective i ∧
      α π = fieldFrobenius A ∧ i π = endToEnd0 A (fieldFrobenius A) := by
  obtain ⟨ℓ, _, hℓ⟩ := FrobeniusWeil.exists_prime_ne_zero k
  let T := Scheme.specAlgebraicClosure k
  let V := Tate.PrimeAdic.Rational A T ℓ
  have hu : IsUnit (ℓ : Γ(Spec (.of k), ⊤)) := by
    simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  obtain ⟨hf, hd⟩ : Module.Finite ℚ_[ℓ] V ∧ finrank ℚ_[ℓ] V = 2 * g :=
    (Tate.PrimeAdic.geometricPrimeAdicRank _ A g hA ℓ hu (AlgebraicClosure k) T.hom).2
  let := hf
  let : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hd, hg]; exact Module.finrank_pos)
  let : Nontrivial (AbelianScheme.End0 A) :=
    (Tate.PrimeAdic.rationalEndAction T ℓ A).toRingHom.domain_nontrivial
  let := (homFiniteFreeField k A A).2
  let : Module.Finite ℚ (Hom0 A A) := inferInstanceAs (Module.Finite ℚ (ℚ ⊗[ℤ] (A ⟶ A)))
  let : Module.Finite ℚ (AbelianScheme.End0 A) := Module.Finite.equiv
    (CategoryTheory.End.linearEquiv (R := ℚ) (X := Rationalization.of A)).symm
  obtain ⟨i, hi⟩ := extendOrderHom ((endToEnd0 A).comp α)
  obtain ⟨x, hx⟩ := central_mem_field i (extendRationalTateEndAction A ℓ)
    (tateEnd_injective A ℓ hℓ) (hg.symm.trans hd.symm) (frobeniusInCenter A)
  change i x = endToEnd0 A (fieldFrobenius A) at hx
  have hI : IsIntegral ℤ x := by
    apply (isIntegral_algHom_iff (i.restrictScalars ℤ) i.injective).mp
    change IsIntegral ℤ (i x)
    rw [hx]
    let : IsAbelianVariety A.X := (isAbelianVariety_iff_geometricallyConnected A.X).mpr
      ⟨A.proper, A.smooth, A.geometricallyConnected⟩
    exact (FrobeniusWeil.isIntegral_int_iff (Ring.toIntAlgebra _) _ _).mp
      (FrobeniusWeil.isIntegral_frobenius A.X)
  let π : 𝓞 L := ⟨x, hI⟩
  refine ⟨π, i, i.injective, integralEnd_injective A ?_, hx⟩
  exact (hi π).symm.trans hx

end Langlands.AbelianVariety
