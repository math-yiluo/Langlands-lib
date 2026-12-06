import Langlands.Cohomology.EtaleSmoothProperInertia.InertiaFixedRing
import Langlands.Galois.Local.SeparableHenselian

/-!
# Base maps for geometric Frobenius specialization at a Harris place
-/

noncomputable section

universe u

open NumberField IsDedekindDomain IsLocalRing
open Langlands.GaloisRepresentation Langlands.Cohomology.EtaleSmoothProperInertia
open scoped Valued

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisKottwitz

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "O" => HeightOneSpectrum.valuationSubringAtPrime F v
local notation "A" => Langlands.Cohomology.EtaleSmoothProperInertia.localClosureIntegers v
local notation "Ω" => AlgebraicClosure (Global.FiniteCompletion F v)
local notation "φ" => valuationSubringToLocalClosureIntegers v

/-- The valuation ring of the algebraic closure of the completion is strictly henselian. -/
theorem localClosureIntegers_isStrictlyHenselian : IsStrictlyHenselianLocalRing A where
  toHenselianLocalRing := LocalGalois.Separable.sepClosed_henselian A
  isSepClosed_residueField := by
    let := LocalGalois.residue_isAlgClosed A
    infer_instance

/-- The embedding of the place localization into the integers of the completed closure is local.
The maximal ideals on both sides are detected by the strict inequality in the valuation. -/
instance valuationSubringToLocalClosureIntegers_isLocalHom : IsLocalHom φ := by
  constructor
  intro x hx
  by_contra hn
  have ho : v.valuation F (x : F) < 1 := by
    have h (B : ValuationSubring F) (e : B = (v.valuation F).valuationSubring)
        (y : B) : y ∈ maximalIdeal B ↔ v.valuation F (y : F) < 1 := by
      subst B
      exact Valuation.mem_maximalIdeal_iff F (v.valuation F)
    exact (h O (HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring v) x).mp hn
  have hnorm : ‖FinitePlace.embedding v (x : F)‖ < 1 := by
    rw [FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def]
    exact_mod_cast (WithZeroMulInt.toNNReal_lt_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mpr ho
  have hmem : φ x ∈ maximalIdeal A := by
    apply (Valuation.mem_maximalIdeal_iff Ω
      (LocalGalois.spectralValuation (Global.FiniteCompletion F v) Ω)).mpr
    change spectralNorm _ _
        (algebraMap (Global.FiniteCompletion F v) Ω (FinitePlace.embedding v (x : F))) < 1
    rw [spectralNorm_extends]
    exact hnorm
  exact hmem hx

/-- The induced closed geometric point above the residue field of the place localization. -/
def localGeometricResidueMap : ResidueField O →+* LocalResidueClosure v :=
  ResidueField.map φ

theorem localGeometricResidueMap_comp_residue :
    (localGeometricResidueMap v).comp (residue O) = (residue A).comp φ :=
  rfl

/-- Both routes from the place localization to the completed algebraic closure coincide. -/
theorem localClosureIntegers_genericMap :
    (A).subtype.comp φ =
      (closureRingHom v).comp
        ((algebraMap F (AlgebraicClosure F)).comp (algebraMap O F)) := by
  ext x
  exact (closureRingHom_algebraMap v (x : F)).symm

/-- The local Galois action on the integers of the algebraic closure of the completion. -/
abbrev localClosureIntegerAut (g : LocalGroup v) : A ≃+* A :=
  (LocalGalois.integerAut (Global.FiniteCompletion F v) Ω g).toRingEquiv

theorem localClosureIntegerAut_comp_base (g : LocalGroup v) :
    (localClosureIntegerAut v g).toRingHom.comp φ = φ := by
  ext x
  exact g.commutes (FinitePlace.embedding v (x : F))

theorem localClosureIntegerAut_comp_generic (g : LocalGroup v) :
    g.toRingHom.comp (A).subtype = (A).subtype.comp (localClosureIntegerAut v g).toRingHom :=
  rfl

theorem localClosureIntegerAut_comp_residue (g : LocalGroup v) :
    (localResidueAction v g).toRingHom.comp (residue A) =
      (residue A).comp (localClosureIntegerAut v g).toRingHom :=
  RingHom.ext fun x => LocalGalois.residueHom_apply (Global.FiniteCompletion F v) Ω g x

/-- The inverse of the `j`-th geometric Frobenius power acts on the residue closure by the
`j`-th iterate of the cardinality power. -/
theorem localResidueAction_geometricFrobeniusLift_pow_inv_apply (j : ℕ)
    (x : LocalResidueClosure v) :
    localResidueAction v ((geometricFrobeniusLift v ^ j)⁻¹) x =
      x ^ (residueCardinality v ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, mul_inv_rev, map_mul, AlgEquiv.mul_apply, ih,
        geometricFrobeniusLift_spec, pow_succ (residueCardinality v), pow_mul]

end Langlands.Shimura.PEL.HarrisKottwitz
