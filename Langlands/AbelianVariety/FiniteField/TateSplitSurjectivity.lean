import Langlands.AbelianVariety.FiniteField.AuxiliarySplittingPrime
import Langlands.AbelianVariety.FiniteField.RationalFrobeniusIntertwiners
import Langlands.AbelianVariety.FiniteField.StableIsotropicSubspaces
import Langlands.Algebra.SemisimpleScalarExtensionProof
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Split Frobenius and surjectivity on rational Tate modules

At a splitting prime the rational Tate Frobenius is spanned by its
eigenspaces. This is the splitting condition in Tate's Proposition 2.
-/

noncomputable section

open AlgebraicGeometry Module Polynomial
open scoped Polynomial TensorProduct

namespace Langlands.AbelianVariety

/-- Eigenspaces span a semisimple endomorphism annihilated by a nonzero split polynomial. -/
theorem iSup_eigenspace_eq_top_of_split_annihilator
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]
    {a : End F V} (ha : a.IsSemisimple) {p : F[X]} (hp : p ≠ 0)
    (hs : p.Splits) (hz : aeval a p = 0) :
    ⨆ μ, a.eigenspace μ = ⊤ := by
  let W := ⨆ μ, a.eigenspace μ
  have hW : W ∈ a.invtSubmodule := by
    rw [End.mem_invtSubmodule_iff_map_le]
    change (⨆ μ, a.eigenspace μ).map a ≤ W
    rw [Submodule.map_iSup]
    exact iSup_le fun μ => ((End.mem_invtSubmodule_iff_map_le a).mp
      (a.eigenspace_mem_invtSubmodule μ)).trans (le_iSup _ μ)
  obtain ⟨C, hC, hWC⟩ := End.isSemisimple_iff.mp ha W hW
  suffices C = ⊥ by simpa [this] using hWC.sup_eq_top
  by_contra hC₀
  let : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC₀
  let b : End F C := a.restrict hC
  have hrestrict (q : F[X]) (x : C) : ((aeval b q x : C) : V) = aeval a q x := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hf, hg]
    | monomial n c =>
        simp only [Polynomial.aeval_monomial, End.mul_apply, Module.algebraMap_end_apply,
          Submodule.coe_smul]
        have hpow : b ^ n = _ := End.pow_restrict (f' := a) n
          (fun (v : V) (hv : v ∈ C) => hC hv)
        rw [hpow, LinearMap.coe_restrict_apply]
  have hzero : aeval b p = 0 := by
    ext x
    simpa [hz] using hrestrict p x
  have hi : IsIntegral F b := IsIntegral.of_finite F b
  have hsplit := hs.of_dvd hp (minpoly.dvd F b hzero)
  obtain ⟨μ, hμ⟩ := Multiset.exists_mem_of_ne_zero
    (hsplit.roots_ne_zero (Nat.ne_of_gt (minpoly.natDegree_pos hi)))
  obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff _).mp
    (End.hasEigenvalue_of_isRoot ((Polynomial.mem_roots (minpoly.ne_zero hi)).mp hμ))
  have hxW : (x : V) ∈ W := by
    apply le_iSup (fun μ => a.eigenspace μ) μ
    exact End.mem_eigenspace_iff.mpr (congrArg Subtype.val (End.mem_eigenspace_iff.mp hx))
  exact hx₀ (Subtype.ext (Submodule.disjoint_def.mp hWC.disjoint x hxW x.property))

end Langlands.AbelianVariety

namespace Langlands.AbelianScheme

universe u

variable {k : Type u} [Field k] [Finite k]
variable (A : AbelianScheme (Spec (.of k)))

/-- The rational Tate module is spanned by Frobenius eigenspaces at a splitting prime. -/
theorem rationalTateFrobenius_iSup_eigenspace_eq_top
    [Module.Finite ℚ (End0 A)]
    {g ℓ : ℕ} [Fact ℓ.Prime] (hg : A.HasRelativeDimension g) (hℓ : (ℓ : k) ≠ 0)
    (hs : ((frobeniusMinimalPolynomial A).map (algebraMap ℚ ℚ_[ℓ])).Splits) :
    ⨆ μ, (rationalTateFrobenius A ℓ).eigenspace μ = ⊤ := by
  let := rationalTateAtClosure_finite hg hℓ
  refine AbelianVariety.iSup_eigenspace_eq_top_of_split_annihilator
    (rationalTateFrobenius_isSemisimple A ℓ)
    (Polynomial.map_ne_zero (frobeniusMinimalPolynomial_separable A).ne_zero) hs ?_
  rw [← Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℚ ℚ_[ℓ] _).symm]
  exact aeval_rationalTateFrobenius_frobeniusMinimalPolynomial A ℓ

/-- A splitting prime for Frobenius can be chosen away from the characteristic and
any specified finite set. -/
theorem exists_rationalTateFrobenius_split [Module.Finite ℚ (End0 A)]
    (S : Finset Nat.Primes) :
    ∃ ℓ : Nat.Primes, ℓ ∉ S ∧ (ℓ.val : k) ≠ 0 ∧
      AbelianVariety.SplitsOverPadic (frobeniusMinimalPolynomial A) ℓ := by
  let char : Nat.Primes := ⟨ringChar k, FiniteField.ringChar_prime⟩
  obtain ⟨ℓ, hℓ, hs⟩ := AbelianVariety.exists_splitsOverPadic _
    (frobeniusMinimalPolynomial_separable A) (insert char S)
  refine ⟨ℓ, fun hm => hℓ (Finset.mem_insert_of_mem hm), ?_, hs⟩
  intro hz
  have hd := (CharP.cast_eq_zero_iff k (ringChar k) ℓ.val).mp hz
  rcases (Nat.dvd_prime ℓ.property).mp hd with h | h
  · exact char.property.ne_one h
  · exact hℓ (Finset.mem_insert.mpr (Or.inl (Subtype.ext h.symm)))

omit [Finite k] in
private theorem etale_end0Center [Module.Finite ℚ (End0 A)] :
    Algebra.Etale ℚ (Subalgebra.center ℚ (End0 A)) := by
  let C := Subalgebra.center ℚ (End0 A)
  let : Module.Finite ℚ C := inferInstance
  let : IsArtinianRing C := IsArtinianRing.of_finite ℚ C
  let : IsReduced C := isReduced_end0Center A
  let (m : MaximalSpectrum C) : Field (C ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  let : Finite {I : Ideal C // I.IsMaximal} := (IsArtinianRing.setOfPred_isMaximal_finite C).to_subtype
  have hC : Finite (MaximalSpectrum C) := Finite.of_equiv _ (MaximalSpectrum.equivSubtype C).symm
  have hQ (m : MaximalSpectrum C) : Module.Finite ℚ (C ⧸ m.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℚ m.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  refine (Algebra.Etale.iff_exists_algEquiv_prod ℚ C).mpr
    ⟨MaximalSpectrum C, hC, (fun m => C ⧸ m.asIdeal), inferInstance,
      inferInstance, (IsArtinianRing.equivPi C).restrictScalars ℚ, fun m => ?_⟩
  let := hQ m
  exact ⟨hQ m, inferInstance⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "V" => Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure k) ℓ
local notation "π" => rationalTateFrobenius A ℓ

omit [Finite k] in
/-- The action of the scalar-extended rational endomorphism algebra on the rational Tate
module. -/
def extendRationalTateEndAction : ℚ_[ℓ] ⊗[ℚ] End0 A →ₐ[ℚ_[ℓ]] Module.End ℚ_[ℓ] V :=
  AlgHom.liftEquiv ℚ ℚ_[ℓ] (End0 A) (Module.End ℚ_[ℓ] V)
    (Tate.PrimeAdic.rationalEndAction (Scheme.specAlgebraicClosure k) ℓ A)

omit [Finite k] in
@[simp] theorem extendRationalTateEndAction_tmul (c : ℚ_[ℓ]) (f : End0 A) :
    extendRationalTateEndAction A ℓ (c ⊗ₜ[ℚ] f) =
      c • Tate.PrimeAdic.rationalEndAction (Scheme.specAlgebraicClosure k) ℓ A f :=
  rfl

omit [Finite k] in
/-- The image of the scalar-extended endomorphism algebra is semisimple. -/
theorem isSemisimpleRing_extendRationalTateEndAction_range [Module.Finite ℚ (End0 A)] :
    IsSemisimpleRing (extendRationalTateEndAction A ℓ).range := by
  let : IsSemisimpleRing (ℚ_[ℓ] ⊗[ℚ] End0 A) :=
    Langlands.Algebra.semisimpleScalarExtension ℚ ℚ_[ℓ] (End0 A)
      (isSemisimpleRing_end0 A) (Or.inr (etale_end0Center A))
  let ρ := extendRationalTateEndAction A ℓ
  exact ρ.rangeRestrict.toRingHom.isSemisimpleRing_of_surjective ρ.rangeRestrict_surjective

/-- Every scalar-extended rational endomorphism commutes with the Tate Frobenius. -/
theorem extendRationalTateEndAction_range_le_centralizer :
    (extendRationalTateEndAction A ℓ).range ≤
      Subalgebra.centralizer ℚ_[ℓ] ({π} : Set (Module.End ℚ_[ℓ] V)) := by
  rintro f ⟨z, rfl⟩
  let C := Subalgebra.centralizer ℚ_[ℓ] ({π} : Set (Module.End ℚ_[ℓ] V))
  change extendRationalTateEndAction A ℓ z ∈ C
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
      rw [extendRationalTateEndAction_tmul]
      apply C.smul_mem
      apply (Subalgebra.mem_centralizer_iff ℚ_[ℓ]).mpr
      intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      let ρ := Tate.PrimeAdic.rationalEndAction (Scheme.specAlgebraicClosure k) ℓ A
      have h : Commute (endToEnd0 A (fieldFrobenius A)) x :=
        (Subalgebra.mem_center_iff.mp (frobeniusInCenter A).property x).symm
      have hπ : ρ (endToEnd0 A (fieldFrobenius A)) = π :=
        rationalTateIntegralEndAction_apply ℓ (fieldFrobenius A)
      simpa only [hπ] using (h.map ρ).eq
  | add x y hx hy => simpa only [map_add] using C.add_mem hx hy

/-- Tate's splitting-prime surjectivity follows when every invariant Lagrangian is
the image of a scalar-extended endomorphism. -/
theorem extendRationalTateEndAction_range_eq_centralizer_of_split
    [Module.Finite ℚ (End0 A)] {g : ℕ} (hg : A.HasRelativeDimension g) (hℓ : (ℓ : k) ≠ 0)
    (hs : ((frobeniusMinimalPolynomial A).map (algebraMap ℚ ℚ_[ℓ])).Splits)
    {B : LinearMap.BilinForm ℚ_[ℓ] V} (halt : B.IsAlt) (hn : B.Nondegenerate)
    {q : ℚ_[ℓ]} (hq : q ≠ 0) (hscale : ∀ x y, B (π x) (π y) = q * B x y)
    (hr : AbelianVariety.StableLagrangianRanges π B g (extendRationalTateEndAction A ℓ).range) :
    (extendRationalTateEndAction A ℓ).range =
      Subalgebra.centralizer ℚ_[ℓ] ({π} : Set (Module.End ℚ_[ℓ] V)) := by
  obtain ⟨hf, hdim⟩ : Module.Finite ℚ_[ℓ] V ∧ finrank ℚ_[ℓ] V = 2 * g := by
    have hu : IsUnit (ℓ : Γ(Spec (.of k), ⊤)) := by
      simpa using hℓ.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    exact (Tate.PrimeAdic.geometricPrimeAdicRank _ A g hg ℓ hu
      (AlgebraicClosure k) (Scheme.specAlgebraicClosure k).hom).2
  let := hf
  let := isSemisimpleRing_extendRationalTateEndAction_range A ℓ
  exact le_antisymm (extendRationalTateEndAction_range_le_centralizer A ℓ)
    (AbelianVariety.centralizer_le_of_stableLagrangianRanges g hdim halt hn hq hscale
      (rationalTateFrobenius_isSemisimple A ℓ)
      (rationalTateFrobenius_iSup_eigenspace_eq_top A hg hℓ hs) _ hr)

end Langlands.AbelianScheme

#print axioms Langlands.AbelianVariety.iSup_eigenspace_eq_top_of_split_annihilator
#print axioms Langlands.AbelianScheme.rationalTateFrobenius_iSup_eigenspace_eq_top
#print axioms Langlands.AbelianScheme.exists_rationalTateFrobenius_split
#print axioms Langlands.AbelianScheme.extendRationalTateEndAction
#print axioms Langlands.AbelianScheme.extendRationalTateEndAction_tmul
#print axioms Langlands.AbelianScheme.etale_end0Center
#print axioms Langlands.AbelianScheme.isSemisimpleRing_extendRationalTateEndAction_range
#print axioms Langlands.AbelianScheme.extendRationalTateEndAction_range_le_centralizer
#print axioms Langlands.AbelianScheme.extendRationalTateEndAction_range_eq_centralizer_of_split
