import Langlands.Algebra.NumberFieldReducedCharpolyLocality
import Langlands.Algebra.ReducedCharpolyRegularPowers
import Langlands.Shimura.Unitary.PlaceTensorEmbedding
import Langlands.Shimura.Unitary.HarrisCMTypePlaces
import Langlands.Shimura.Unitary.KottwitzChart
import Langlands.Global.PrimeToFiniteAdeles

/-! # Rational realization from completed embeddings away from a split prime -/

noncomputable section
open NumberField Polynomial Module
open scoped TensorProduct NumberField

namespace Langlands.Shimura.PlaceTensor
open Global Global.AdelicFunctoriality CentralSimple KottwitzUnramified

variable {K S A : Type} [Field K]
  [CommRing S] [Algebra K S] [FiniteDimensional K S]
  [Ring A] [Algebra K A] [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

/-- An embedding carrying a specified generator to an element with reduced characteristic
polynomial equal to its minimal polynomial in the source. -/
structure Realization (K S A : Type) [Field K] [CommRing S] [Algebra K S]
    [Ring A] [Algebra K A] [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]
    (s : S) where
  hom : S →ₐ[K] A
  injective : Function.Injective hom
  characteristic : reducedCharpoly K A (hom s) = minpoly K s

variable {s : S}

/-- A faithful embedding after extension of scalars realizes the polynomial locally,
even when the completed target algebra is nonsplit. -/
theorem reducedCharpoly_localMap (hs : Algebra.adjoin K {s} = ⊤)
    (hd : finrank K S = reducedDegree K A) (L : Type) [Field L] [Algebra K L]
    (φ : L ⊗[K] S →ₐ[L] L ⊗[K] A) (hφ : Function.Injective φ) :
    letI := isSimpleRing_baseChange K A L
    letI := isCentral_baseChange K A L
    reducedCharpoly L (L ⊗[K] A) (φ (1 ⊗ₜ[K] s)) = (minpoly K s).map (algebraMap K L) := by
  let := isSimpleRing_baseChange K A L
  let := isCentral_baseChange K A L
  have hd' := natDegree_minpoly_of_adjoin_eq_top (adjoin_tmul_eq_top («L» := L) hs)
  rw [Module.finrank_baseChange, hd] at hd'
  have he : minpoly L ((1 : L) ⊗ₜ[K] s) = (minpoly K s).map (algebraMap K L) := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      ((minpoly.monic (Algebra.IsIntegral.isIntegral s)).map _) (minpoly.dvd L _ ?_) ?_).symm
    · rw [aeval_map_algebraMap]
      change aeval ((Algebra.TensorProduct.includeRight : S →ₐ[K] L ⊗[K] S) s) _ = 0
      rw [aeval_algHom_apply, minpoly.aeval, map_zero]
    · rw [natDegree_map, natDegree_minpoly_of_adjoin_eq_top hs, hd, hd']
  rw [← he, ← minpoly.algHom_eq φ hφ]
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    (reducedCharpoly_monic _ _ _) (minpoly.dvd L _ (aeval_reducedCharpoly _)) ?_
  rw [reducedCharpoly_natDegree, reducedDegree_baseChange, minpoly.algHom_eq φ hφ, hd']

/-- Lift the generator of the source to a rational element realizing the polynomial. -/
theorem realization_of_reducedCharpoly (hs : Algebra.adjoin K {s} = ⊤)
    (hsep : (minpoly K s).Separable) (a : A) (ha : reducedCharpoly K A a = minpoly K s) :
    Nonempty (Realization K S A s) := by
  let b := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral s) hs
  have hm : minpoly K a = minpoly K b.gen :=
    (minpoly_eq_reducedCharpoly_of_separable a (ha.symm ▸ hsep)).trans ha
  have h : aeval a (minpoly K b.gen) = 0 := by rw [← hm, minpoly.aeval]
  refine ⟨b.lift a h, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    obtain ⟨f, rfl⟩ := b.exists_eq_aeval' x
    rw [b.lift_aeval] at hx
    have hd := minpoly.dvd K a hx
    rw [hm] at hd
    obtain ⟨q, rfl⟩ := hd
    rw [aeval_mul, minpoly.aeval, zero_mul]
  · change reducedCharpoly K A (b.lift a h b.gen) = _
    rw [b.lift_gen, ha]

omit [FiniteDimensional K S] in
/-- Realization in a division algebra forces irreducibility of the regular polynomial. -/
theorem Realization.irreducible (r : Realization K S A s) (hsep : (minpoly K s).Separable)
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) : Irreducible (minpoly K s) := by
  let : DivisionRing A := DivisionRing.ofIsUnitOrEqZero fun a =>
    (em (a = 0)).elim Or.inr fun ha => Or.inl (hdiv a ha)
  rw [← r.characteristic] at hsep ⊢
  rw [← minpoly_eq_reducedCharpoly_of_separable _ hsep]
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)

variable [NumberField K] [IsTotallyComplex K] [Algebra ℚ S] [IsScalarTower ℚ K S]
    [Algebra ℚ A] [IsScalarTower ℚ K A] {n p : ℕ} [Fact p.Prime]

/-- It suffices to embed away from one rational prime where the target is split. -/
theorem realization_of_away (hs : Algebra.adjoin K {s} = ⊤)
    (hsep : (minpoly K s).Separable) (hd : finrank K S = n) (ha : finrank K A = n ^ 2)
    (c : PlaceCharts K A (rationalPrimePlace p) n)
    (f : ∀ u : PrimeToFinitePlace p, CenterMap u.1 K S A)
    (hf : ∀ u, Function.Injective (f u).hom) : Nonempty (Realization K S A s) := by
  let B : CSA K := { toAlgCat := AlgCat.of K A }
  have hdeg : reducedDegree K A = n := by rw [reducedDegree, ha, pow_two, Nat.sqrt_eq]
  have hpos : 0 < n := hdeg ▸ reducedDegree_pos K A
  obtain ⟨a, h⟩ := exists_reducedCharpoly_of_local B (minpoly K s)
    (minpoly.monic (Algebra.IsIntegral.isIntegral s)) hsep
    ((natDegree_minpoly_of_adjoin_eq_top hs).trans (hd.trans hdeg.symm)) (by
      intro w hw
      let v := Langlands.ClassFieldTheory.Global.placeBelow ℚ w
      have hv : w.asIdeal.LiesOver v.asIdeal := Langlands.ClassFieldTheory.Global.liesOver_placeBelow ℚ w
      have haway : (p : 𝓞 ℚ) ∉ v.asIdeal := by
        intro hp
        have hv' : w.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := eq_rationalPrimePlace p hp ▸ hv
        exact hw ⟨n, hpos, ⟨c ⟨w, hv'⟩⟩⟩
      let u : PrimeToFinitePlace p := ⟨v, haway⟩
      let w' : FinitePlacesAbove K u.1 := ⟨w, hv⟩
      exact ⟨⟨_, reducedCharpoly_localMap hs (hd.trans hdeg.symm) (w.adicCompletion K)
        ((f u).localMap w') ((f u).localMap_injective w' (hf u))⟩⟩)
  exact realization_of_reducedCharpoly hs hsep (a : A) h

end Langlands.Shimura.PlaceTensor
