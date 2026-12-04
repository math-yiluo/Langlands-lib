import Langlands.AbelianScheme.RegularModel.MulticrossBranchAlgebra
import Langlands.AlgebraicGeometry.RegularConductorLocalization
import Mathlib.RingTheory.PowerSeries.Inverse
import WeilConjectures.RingTheory.ReducedNormalIffIntegrallyClosedTotalFractions

/-! # The diagonal residue criterion for completed branch algebras -/

universe u

noncomputable section

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k]

private theorem isIntegrallyClosed_branchProduct (r : ℕ) :
    IsIntegrallyClosed (Fin r → PowerSeries k) := by
  let P := Fin r → PowerSeries k
  apply (isIntegrallyClosed_iff_isIntegrallyClosedIn (FractionRing P)).mpr
  refine (reduced_normal_iff_integrallyClosed_totalFractions P
    (minimalPrimes.finite_of_isNoetherianRing P)).2.mpr ?_
  exact ⟨r, fun _ ↦ CommRingCat.of (PowerSeries k), fun _ ↦ ⟨inferInstance, inferInstance⟩,
    ⟨RingEquiv.refl P⟩⟩

private theorem mem_jacobson_branchProduct {r : ℕ} (f : Fin r → PowerSeries k) :
    f ∈ (⊥ : Ideal (Fin r → PowerSeries k)).jacobson ↔ ∀ i, PowerSeries.constantCoeff (f i) = 0 := by
  classical
  rw [Ideal.mem_jacobson_bot]
  constructor
  · intro h i
    by_contra hn
    let b : Fin r → PowerSeries k := fun _ ↦ PowerSeries.C (-(PowerSeries.constantCoeff (f i))⁻¹)
    have hb := PowerSeries.isUnit_iff_constantCoeff.mp ((h b).apply i)
    apply hb.ne_zero
    change PowerSeries.constantCoeff (f i * b i + 1) = 0
    simp [b, hn]
  · intro h b
    apply Pi.isUnit_iff.mpr
    intro i
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (PowerSeries.constantCoeff (f i * b i + 1))
    simp [h i]

/-- The diagonal residue condition is intrinsic to the branch algebra. It says that a
function agrees with a base scalar modulo the Jacobson radical. -/
theorem equal_constantCoeff_iff_scalar_mod_jacobson {r : ℕ} (f : Fin r → PowerSeries k) :
    (∀ i j, PowerSeries.constantCoeff (f i) = PowerSeries.constantCoeff (f j)) ↔
      ∃ c : k, f - algebraMap k (Fin r → PowerSeries k) c ∈
        (⊥ : Ideal (Fin r → PowerSeries k)).jacobson := by
  constructor
  · intro h
    by_cases hpos : 0 < r
    · let i : Fin r := ⟨0, hpos⟩
      refine ⟨PowerSeries.constantCoeff (f i), (mem_jacobson_branchProduct _).mpr ?_⟩
      intro j
      change PowerSeries.constantCoeff (f j - PowerSeries.C (PowerSeries.constantCoeff (f i))) = 0
      simp [h j i]
    · exact ⟨0, (mem_jacobson_branchProduct _).mpr (fun i ↦ (hpos (Nat.zero_lt_of_lt i.isLt)).elim)⟩
  · rintro ⟨c, hc⟩ i j
    have he (a : Fin r) : PowerSeries.constantCoeff (f a) = c := by
      have ha := (mem_jacobson_branchProduct _).mp hc a
      change PowerSeries.constantCoeff (f a - PowerSeries.C c) = 0 at ha
      simpa [sub_eq_zero] using ha
    exact (he i).trans (he j).symm

/-- If an injective homomorphism has exactly the diagonal residue subalgebra as image,
it identifies its domain with the multicross ring. -/
def algEquivMulticrossRingOfDiagonalImage {A : Type u} [CommRing A] [Algebra k A] {r : ℕ}
    (f : A →ₐ[k] (Fin r → PowerSeries k)) (hf : Function.Injective f)
    (hdiag : ∀ a i j, PowerSeries.constantCoeff (f a i) = PowerSeries.constantCoeff (f a j))
    (hpre : ∀ b, (∀ i j, PowerSeries.constantCoeff (b i) = PowerSeries.constantCoeff (b j)) →
      ∃ a, f a = b) : A ≃ₐ[k] multicrossRing k r :=
  AlgEquiv.ofBijective (f.codRestrict _ hdiag)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun b ↦ by
      obtain ⟨a, ha⟩ := hpre b.val b.property
      exact ⟨a, Subtype.ext ha⟩⟩

/-- Suppose a ring embeds in a product of formal disc rings as a finite subalgebra
with a regular conductor element. If the ring is isomorphic to a multicross ring,
its image in the product contains every tuple with diagonal residues. -/
theorem diagonalImage_of_algEquivMulticrossRing {A : Type u} [CommRing A] [Algebra k A] {r s : ℕ}
    [Algebra A (Fin r → PowerSeries k)] [IsScalarTower k A (Fin r → PowerSeries k)]
    [Module.Finite A (Fin r → PowerSeries k)]
    (e : A ≃ₐ[k] multicrossRing k s)
    (hf : Function.Injective (algebraMap A (Fin r → PowerSeries k)))
    (a : A) (ha : ∀ b : Fin r → PowerSeries k,
      ∃ x : A, algebraMap A _ x = algebraMap A _ a * b)
    (ha' : algebraMap A (Fin r → PowerSeries k) a ∈ nonZeroDivisors (Fin r → PowerSeries k))
    (b : Fin r → PowerSeries k)
    (hb : ∀ i j, PowerSeries.constantCoeff (b i) = PowerSeries.constantCoeff (b j)) :
    ∃ x : A, algebraMap A _ x = b := by
  letI : IsIntegrallyClosed (Fin r → PowerSeries k) := isIntegrallyClosed_branchProduct r
  letI : IsIntegrallyClosed (Fin s → PowerSeries k) := isIntegrallyClosed_branchProduct s
  letI : Module.Finite (multicrossRing k s) (Fin s → PowerSeries k) := finite_multicrossBranchAlgebra k s
  obtain ⟨E, hE⟩ := Langlands.AlgebraicGeometry.exists_algEquiv_of_regularConductors e hf a ha ha'
    (show Function.Injective (algebraMap (multicrossRing k s) (Fin s → PowerSeries k)) from Subtype.val_injective)
    (multicrossParameter k s)
    (fun f ↦ ⟨⟨_, multicrossParameter_mul_mem k s f⟩, rfl⟩)
    (multicrossParameter_mem_nonZeroDivisors k s)
  obtain ⟨c, hc⟩ := (equal_constantCoeff_iff_scalar_mod_jacobson b).mp hb
  have hEb : E b - algebraMap k (Fin s → PowerSeries k) c ∈
      (⊥ : Ideal (Fin s → PowerSeries k)).jacobson := by
    have hm : E (b - algebraMap k (Fin r → PowerSeries k) c) ∈
        (Ideal.map E.toRingHom (⊥ : Ideal (Fin r → PowerSeries k)).jacobson) := Ideal.mem_map_of_mem _ hc
    rwa [Ideal.map_jacobson_of_bijective E.bijective, Ideal.map_bot, map_sub, E.commutes] at hm
  let z : multicrossRing k s := ⟨E b, (equal_constantCoeff_iff_scalar_mod_jacobson _).mpr ⟨c, hEb⟩⟩
  refine ⟨e.symm z, E.injective ?_⟩
  rw [hE, AlgEquiv.apply_symm_apply]
  rfl

end Langlands.AbelianScheme
