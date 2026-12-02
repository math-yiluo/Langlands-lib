import Langlands.Shimura.DecompositionGroupAction
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Valuation.Integral
import WeilConjectures.RingTheory.InertiaIndEtale

/-!
# A strictly henselian ring fixed by the local inertia group
-/

noncomputable section

universe u

open IsDedekindDomain NumberField Langlands.GaloisRepresentation
open Langlands.Shimura.DecompositionGroupAction
open scoped Valued

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)

/-- Elements of the valuation ring `O_(v)` have norm at most one in the completion. -/
theorem norm_embedding_le_one_of_mem_valuationSubringAtPrime
    (x : HeightOneSpectrum.valuationSubringAtPrime F v) :
    ‖FinitePlace.embedding v (x : F)‖ ≤ 1 := by
  have hv : v.valuation F (x : F) ≤ 1 :=
    HeightOneSpectrum.valuationSubringAtPrime_le_valuation v x.2
  rw [FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def]
  exact NNReal.coe_le_one.mpr
    ((WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mpr hv)

/-- The integers of the spectral valuation on an algebraic closure of the completion at `v`. -/
abbrev localClosureIntegers :=
  Langlands.LocalGalois.extensionIntegers (Global.FiniteCompletion F v)
    (AlgebraicClosure (Global.FiniteCompletion F v))

/-- Mathlib's chosen embedding of `F̄` into an algebraic closure of the completion at `v`, as a
ring homomorphism. -/
def closureRingHom : AlgebraicClosure F →+* AlgebraicClosure (Global.FiniteCompletion F v) :=
  letI : Algebra F (Global.FiniteCompletion F v) :=
    (NumberField.FinitePlace.embedding (K := F) v).toAlgebra
  (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v)).toRingHom

theorem closureRingHom_algebraMap (x : F) :
    closureRingHom v (algebraMap F (AlgebraicClosure F) x) =
      algebraMap (Global.FiniteCompletion F v) (AlgebraicClosure (Global.FiniteCompletion F v))
        (FinitePlace.embedding v x) := by
  let : Algebra F (Global.FiniteCompletion F v) :=
    (NumberField.FinitePlace.embedding (K := F) v).toAlgebra
  exact (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v)).commutes x

theorem closureRingHom_localRestriction (i : LocalGroup v) (x : AlgebraicClosure F) :
    closureRingHom v (AlgEquiv.toRingEquiv (localRestriction v
        (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v)) i) x) =
      AlgEquiv.toRingEquiv i (closureRingHom v x) :=
  localRestriction_commutes v _ i x

/-- The image of `O_(v)` in the integers of the closure of the completion. -/
def valuationSubringToLocalClosureIntegers :
    HeightOneSpectrum.valuationSubringAtPrime F v →+* localClosureIntegers v where
  toFun x := ⟨algebraMap (Global.FiniteCompletion F v)
      (AlgebraicClosure (Global.FiniteCompletion F v)) (FinitePlace.embedding v (x : F)), by
    change spectralNorm _ _ _ ≤ 1
    rw [spectralNorm_extends]
    exact norm_embedding_le_one_of_mem_valuationSubringAtPrime v x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

/-- An element of `F̄` integral over `O_(v)` lands in the integers of the closure of the
completion: these form a valuation ring containing the image of `O_(v)`. -/
theorem closureEmbedding_mem_of_isIntegral {b : AlgebraicClosure F}
    (hb : IsIntegral (HeightOneSpectrum.valuationSubringAtPrime F v) b) :
    closureRingHom v b ∈ localClosureIntegers v := by
  have h := IsIntegral.map_of_comp_eq (valuationSubringToLocalClosureIntegers v)
    (closureRingHom v) (RingHom.ext fun x => by
      change _ = closureRingHom v (algebraMap F (AlgebraicClosure F) (x : F))
      rw [closureRingHom_algebraMap]
      rfl) hb
  exact (Valuation.valuationSubring.integers _).mem_of_integral h

/-- The map from the integral closure `B` of `O_(v)` in `F̄` to the integers of the closure of the
completion. -/
def integralClosureToLocal :
    integralClosure (HeightOneSpectrum.valuationSubringAtPrime F v) (AlgebraicClosure F) →+*
      localClosureIntegers v where
  toFun b := ⟨closureRingHom v b, closureEmbedding_mem_of_isIntegral v b.2⟩
  map_one' := Subtype.ext (map_one (closureRingHom v))
  map_mul' _ _ := Subtype.ext (map_mul (closureRingHom v) _ _)
  map_zero' := Subtype.ext (map_zero (closureRingHom v))
  map_add' _ _ := Subtype.ext (map_add (closureRingHom v) _ _)

/-- The prime of `B` below the maximal ideal of the integers of the closure of the completion. -/
def localPrime :
    Ideal (integralClosure (HeightOneSpectrum.valuationSubringAtPrime F v)
      (AlgebraicClosure F)) :=
  (IsLocalRing.maximalIdeal (localClosureIntegers v)).comap (integralClosureToLocal v)

instance : (localPrime v).IsPrime := Ideal.comap_isPrime _ _

/-- Restrictions of local inertia elements lie in the inertia group of the local prime. -/
theorem localRestriction_mem_inertia {i : LocalGroup v} (hi : i ∈ localInertia v) :
    (localRestriction v (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v)) i :
        Gal(AlgebraicClosure F/F)) ∈ (localPrime v).inertia Gal(AlgebraicClosure F/F) := by
  refine (Ideal.mem_inertia (G := Gal(AlgebraicClosure F/F))).2 fun x => ?_
  have hres : Langlands.LocalGalois.residueHom (Global.FiniteCompletion F v)
      (AlgebraicClosure (Global.FiniteCompletion F v)) i = 1 := hi
  set y : localClosureIntegers v := integralClosureToLocal v x
  have hy := congrArg (fun e => e (IsLocalRing.residue _ y)) hres
  change IsLocalRing.residue _ (Langlands.LocalGalois.integerAut _ _ i y) =
    IsLocalRing.residue _ y at hy
  have hmem := Ideal.Quotient.eq.1 hy
  change integralClosureToLocal v (_ - x) ∈ IsLocalRing.maximalIdeal _
  rw [map_sub]
  convert hmem using 2
  apply Subtype.ext
  exact closureRingHom_localRestriction v i x

variable (F) in
/-- The strictly henselian ring `A = (B_Q)^{I_Q}` of inertia invariants at the local prime. -/
abbrev inertiaFixedRing :=
  Ideal.inertiaInvariants F (localPrime v)

instance : Algebra.IsAlgebraic (HeightOneSpectrum.valuationSubringAtPrime F v)
    (AlgebraicClosure F) :=
  haveI := IsLocalization.isAlgebraic F
    (nonZeroDivisors (HeightOneSpectrum.valuationSubringAtPrime F v))
  Algebra.IsAlgebraic.trans _ F _

theorem isStrictlyHenselianLocalRing_inertiaFixedRing :
    IsStrictlyHenselianLocalRing (inertiaFixedRing F v) :=
  Ideal.isStrictlyHenselianLocalRing_inertiaInvariants F (localPrime v)
    ((algebraMap F (AlgebraicClosure F)).injective.comp Subtype.val_injective)

/-- **A strictly henselian ring between `O_(v)` and `F̄` fixed by local inertia.** There is a
strictly henselian local ring `A` with ring maps `O_(v) ⟶ A ⟶ F̄` whose composite is the inclusion,
such that the restriction to `Gal(F̄/F)` of every element of the inertia group at `v` fixes the
image of `A` pointwise. -/
theorem exists_strictlyHenselian_inertiaFixed :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsStrictlyHenselianLocalRing A)
      (φ : HeightOneSpectrum.valuationSubringAtPrime F v →+* A) (ι : A →+* AlgebraicClosure F),
      ι.comp φ = (algebraMap F (AlgebraicClosure F)).comp
          (algebraMap (HeightOneSpectrum.valuationSubringAtPrime F v) F) ∧
        ∀ i ∈ localInertia v,
          (localRestriction v (chosenClosureEmbedding
            (NumberField.FinitePlace.embedding (K := F) v)) i).toRingHom.comp ι = ι := by
  refine ⟨inertiaFixedRing F v, inferInstance, isStrictlyHenselianLocalRing_inertiaFixedRing v,
    algebraMap _ _, (Ideal.inertiaInvariantsToField F (localPrime v)).toRingHom, ?_, ?_⟩
  · rw [← IsScalarTower.algebraMap_eq]
    exact (Ideal.inertiaInvariantsToField F (localPrime v)).comp_algebraMap
  · intro i hi
    ext a
    exact Ideal.inertiaInvariantsToField_fixed F (localPrime v) a
      (localRestriction_mem_inertia v hi)

end Langlands.Cohomology.EtaleSmoothProperInertia
