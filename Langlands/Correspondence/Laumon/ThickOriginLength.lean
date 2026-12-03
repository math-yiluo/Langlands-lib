import Langlands.MathlibBase
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Polynomial.Ideal
import WeilConjectures.AlgebraicGeometry.FormallyUnramifiedSections
import WeilConjectures.AlgebraicGeometry.Sites.StrictlyHenselian
import WeilConjectures.RingTheory.StrictlyHenselianOfDimensionZero

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] {m : ℕ}

local notation "B" => AdjoinRoot ((X : k[X]) ^ m)

/-- The residue homomorphism of the thick origin, given by evaluation at zero. -/
def thickOriginResidue (hm : 0 < m) : B →ₐ[k] k :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId k k) 0 (by simp [hm.ne'])

private theorem thickOriginResidue_surjective (hm : 0 < m) :
    Function.Surjective (thickOriginResidue (k := k) hm) := by
  intro r
  exact ⟨algebraMap k B r, (thickOriginResidue hm).commutes r⟩

private theorem thickOrigin_prime_comap (J : Ideal B) (hJ : J.IsPrime) :
    J.comap (AdjoinRoot.mk ((X : k[X]) ^ m)) = Ideal.span {(X : k[X])} := by
  have hEval : Function.Surjective (Polynomial.evalRingHom (0 : k)) := fun r ↦ ⟨C r, by simp⟩
  have hMax : (Ideal.span {(X : k[X])}).IsMaximal := by
    simpa [Polynomial.ker_evalRingHom] using RingHom.ker_isMaximal_of_surjective _ hEval
  have hle : Ideal.span {(X : k[X])} ≤ J.comap (AdjoinRoot.mk ((X : k[X]) ^ m)) := by
    rw [Ideal.span_singleton_le_iff_mem]
    apply (hJ.comap _).mem_of_pow_mem m
    rw [Ideal.mem_comap, AdjoinRoot.mk_self]
    exact J.zero_mem
  exact (hMax.eq_of_le (hJ.comap _).ne_top hle).symm

private theorem thickOrigin_prime_eq_ker (hm : 0 < m) (J : Ideal B) (hJ : J.IsPrime) :
    J = RingHom.ker (thickOriginResidue (k := k) hm).toRingHom := by
  have hR := RingHom.ker_isMaximal_of_surjective (thickOriginResidue (k := k) hm).toRingHom
    (thickOriginResidue_surjective (k := k) hm)
  apply Ideal.comap_injective_of_surjective _ (AdjoinRoot.mk_surjective (g := (X : k[X]) ^ m))
  rw [thickOrigin_prime_comap J hJ, thickOrigin_prime_comap _ hR.isPrime]

/-- Every prime of a positive thickening of the origin is its origin point. -/
theorem subsingleton_thickOrigin (hm : 0 < m) : Subsingleton (Spec (.of B)) := by
  constructor
  intro x y
  apply PrimeSpectrum.ext
  rw [thickOrigin_prime_eq_ker hm x.asIdeal x.isPrime,
    thickOrigin_prime_eq_ker hm y.asIdeal y.isPrime]

private theorem isLocalRing_thickOrigin (hm : 0 < m) : IsLocalRing B :=
  IsLocalRing.of_unique_max_ideal
    ⟨RingHom.ker (thickOriginResidue hm).toRingHom,
      RingHom.ker_isMaximal_of_surjective _ (thickOriginResidue_surjective hm),
      fun J hJ ↦ thickOrigin_prime_eq_ker hm J hJ.isPrime⟩

private def residueFieldThickOrigin [IsLocalRing B] (hm : 0 < m) :
    IsLocalRing.ResidueField B ≃ₐ[k] k :=
  have hMax : IsLocalRing.maximalIdeal B = RingHom.ker (thickOriginResidue (k := k) hm).toRingHom :=
    (IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective (thickOriginResidue (k := k) hm).toRingHom
        (thickOriginResidue_surjective (k := k) hm))).symm
  (Ideal.quotientEquivAlgOfEq k hMax).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := thickOriginResidue (k := k) hm)
      (thickOriginResidue_surjective (k := k) hm))

/-- The coordinate ring of the thick origin of order `m` has length `m` over itself. -/
theorem length_thickOrigin (hm : 0 < m) : Module.length B B = m := by
  have : IsLocalRing B := isLocalRing_thickOrigin hm
  have hMonic : ((X : k[X]) ^ m).Monic := monic_X.pow _
  have : Module.Finite k B := hMonic.finite_adjoinRoot
  have hDegree : 0 < ((X : k[X]) ^ m).degree := by
    rw [degree_eq_natDegree hMonic.ne_zero, natDegree_pow, natDegree_X, mul_one]
    exact_mod_cast hm
  have : IsLocalHom (algebraMap k B) :=
    AdjoinRoot.isLocalHom_of_monic_of_degree_pos hMonic hDegree
  have hRes : Module.length (IsLocalRing.ResidueField k) (IsLocalRing.ResidueField B) = 1 := by
    rw [← Module.length_eq_of_surjective (M := IsLocalRing.ResidueField B)
      (IsLocalRing.residue_surjective (R := k)), (residueFieldThickOrigin hm).toLinearEquiv.length_eq,
      Module.length_eq_finrank,
      Module.finrank_self, Nat.cast_one]
  have hBasis : Module.finrank k B = ((X : k[X]) ^ m).natDegree :=
    (AdjoinRoot.powerBasis' hMonic).finrank
  rw [← mul_one (Module.length B B), ← hRes, ← IsLocalRing.length_restrictScalars k B B,
    Module.length_eq_finrank, hBasis, natDegree_pow, natDegree_X, mul_one]

private theorem length_self_eq_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Module.length R R = Module.length S S := by
  let : Algebra R S := e.toRingHom.toAlgebra
  let e' := AlgEquiv.ofBijective (Algebra.ofId R S) e.bijective
  exact e'.toLinearEquiv.length_eq.trans (Module.length_eq_of_surjective e.surjective)

/-- The stalk at the thick origin has length `m` as a module over itself. -/
theorem length_thickOrigin_stalk (hm : 0 < m) (x : Spec (.of B)) :
    Module.length ((Spec (.of B)).presheaf.stalk x) ((Spec (.of B)).presheaf.stalk x) = m := by
  have : IsLocalRing B := isLocalRing_thickOrigin hm
  let p : PrimeSpectrum B := x
  have : p.asIdeal.IsPrime := p.isPrime
  have hp : p.asIdeal = IsLocalRing.maximalIdeal B := by
    rw [thickOrigin_prime_eq_ker hm p.asIdeal p.isPrime]
    exact IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective _ (thickOriginResidue_surjective (k := k) hm))
  have hUnits : p.asIdeal.primeCompl ≤ IsUnit.submonoid B := by
    intro r hr
    change r ∉ p.asIdeal at hr
    rw [hp] at hr
    change ¬¬ IsUnit r at hr
    exact Classical.not_not.mp hr
  let e := IsLocalization.atUnits B p.asIdeal.primeCompl (S := Localization.AtPrime p.asIdeal) hUnits
  let e' := (StructureSheaf.stalkIso B p).toRingEquiv
  exact (length_self_eq_of_ringEquiv (e.toRingEquiv.trans e')).symm.trans (length_thickOrigin hm)

/-- A nonempty étale scheme with a single point over a thick origin over an algebraically
closed field maps isomorphically to that origin. -/
theorem isIso_etale_thickOrigin [IsAlgClosed k] (hm : 0 < m)
    {U : Scheme.{u}} [Subsingleton U] (f : U ⟶ Spec (.of B)) [Etale f] (x : U) : IsIso f := by
  have : IsLocalRing B := isLocalRing_thickOrigin hm
  have : Subsingleton (Spec (.of B)) := subsingleton_thickOrigin hm
  have : Subsingleton (PrimeSpectrum B) := ‹Subsingleton (Spec (.of B))›
  have : Nonempty (PrimeSpectrum B) := ⟨IsLocalRing.closedPoint B⟩
  have : IsAlgClosed (IsLocalRing.ResidueField B) :=
    IsAlgClosed.of_ringEquiv k _ (residueFieldThickOrigin (k := k) hm).symm.toRingEquiv
  have : IsStrictlyHenselianLocalRing B :=
    (isStrictlyHenselianLocalRing_of_ringKrullDim_eq_zero.{u,u} B
      (Order.krullDim_eq_zero (α := PrimeSpectrum B))).1
  obtain ⟨s, hs⟩ := Scheme.exists_section_of_etale_of_isStrictlyHenselianLocalRing f x
    (Subsingleton.elim _ _)
  have hOpen : IsOpenImmersion s := FormallyUnramified.isOpenImmersion_of_comp_eq_id f s hs
  have hSurj : Surjective s := ⟨fun y ↦ ⟨IsLocalRing.closedPoint B, Subsingleton.elim _ y⟩⟩
  have : IsIso s := (isIso_iff_isOpenImmersion_and_surjective s).mpr ⟨hOpen, hSurj⟩
  have : IsIso (s ≫ f) := by rw [hs]; infer_instance
  exact IsIso.of_isIso_comp_left s f

/-- The unique stalk of a nonempty one-point étale scheme over the thick origin has the
same length as the thick origin. -/
theorem length_etale_thickOrigin_stalk [IsAlgClosed k] (hm : 0 < m)
    {U : Scheme.{u}} [Subsingleton U] (f : U ⟶ Spec (.of B)) [Etale f] (x : U) :
    Module.length (U.presheaf.stalk x) (U.presheaf.stalk x) = m := by
  have : IsIso f := isIso_etale_thickOrigin hm f x
  let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  exact (length_self_eq_of_ringEquiv e).symm.trans (length_thickOrigin_stalk hm (f x))

end Langlands.Henniart.Laumon
