import Langlands.Endoscopy.Weighted.UnramifiedCoveringStage
import Langlands.Endoscopy.Weighted.TameRootStage
import Langlands.Endoscopy.Weighted.ScalarGalois
import Langlands.CommutativeAlgebra.PerfectDiscProof
import Langlands.Galois.FiniteField.Frobenius

/-! # Disc coordinates compatible with unramified arithmetic Frobenius -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open IsLocalRing ValuativeRel LocalGalois LocalGalois.Separable ClassFieldTheory.Local
open Langlands.Galois.FiniteField

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- Power-series coordinates for a local field with a specified parameter,
including compatibility with maps of finite coefficient fields. -/
structure LocalDisc (t : F) where
  e : PowerSeries 𝓀[F] ≃+* 𝒪[F]
  parameter : (e PowerSeries.X : F) = t
  constant (a) : residue _ (e (PowerSeries.C a)) = a
  compare (k : Type u) [Field k] [Finite k] (ι : k →+* 𝓀[F])
    (f : PowerSeries k →+* 𝒪[F]) : (f PowerSeries.X : F) = t →
      (∀ a, residue _ (f (PowerSeries.C a)) = ι a) →
      ∀ x, f x = e (PowerSeries.map ι x)

namespace LocalDisc

theorem nonempty (p : ℕ) [Fact p.Prime] [CharP F p] {t : F} (ht : FML.ord F t = 1) :
    Nonempty (LocalDisc t) := by
  let A : FieldFrame 𝓀[F] F := ⟨RingEquiv.refl _, t, ht⟩
  have : IsAdicComplete 𝓂[F] 𝒪[F] := by
    let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
    let : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
    infer_instance
  have : CharP ↥𝒪[F] p := (algebraMap ↥𝒪[F] F).charP Subtype.val_injective p
  have : CharP 𝓀[F] p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (residue ↥𝒪[F]), CharP.cast_eq_zero, map_zero])
  obtain ⟨e, ⟨hx, hc, hu⟩, _⟩ := CommutativeAlgebra.perfectDisc.{u,u} p ↥𝒪[F]
    A.integerUniformizer A.irreducible_integerUniformizer
  refine ⟨e, by rw [hx]; rfl, hc, ?_⟩
  intro k _ _ ι f hf hι
  have : CharP k p := ι.charP ι.injective p
  exact hu k ι f (Subtype.ext hf) hι

variable {t : F} (A : LocalDisc t)

/-- The field embedding supplied by constant series. -/
def constants : 𝓀[F] →+* F :=
  (algebraMap ↥𝒪[F] F).comp (A.e.toRingHom.comp PowerSeries.C)

theorem natural {L : Type u} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {s : L} (B : LocalDisc s)
    (f : ↥𝒪[F] →+* ↥𝒪[L]) [IsLocalHom f] (ht : (f (A.e PowerSeries.X) : L) = s)
    (x : PowerSeries 𝓀[F]) :
    f (A.e x) = B.e (PowerSeries.map (ResidueField.map f) x) := by
  apply B.compare _ _ (f.comp A.e.toRingHom) ht
  intro a
  change residue _ (f (A.e (PowerSeries.C a))) = _
  rw [← ResidueField.map_residue, A.constant]

end LocalDisc

namespace PrimeDescent.UnramifiedStage
variable (Q : UnramifiedStage F)

private theorem frobenius_residue (z : 𝒪[Q.K]) :
    IsLocalRing.residue _ (RationalLie.onIntegers Q.frobenius z) = (IsLocalRing.residue _ z) ^ Nat.card 𝓀[F] := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let j := spectralFiniteExtensionIntegerEquiv F Q.K
  apply (ResidueField.mapEquiv j).injective
  rw [map_pow, ← Nat.card_congr (localResidueEquiv F).toEquiv]
  exact finiteUnramifiedFrobenius_residue F Q.K Q.unramified (IsLocalRing.residue _ (j z))

/-- A uniformizer from the base gives the coefficientwise Frobenius law. -/
theorem frobenius_disc {t : F} (B : LocalDisc (algebraMap F Q.K t))
    [Algebra 𝓀[F] 𝓀[Q.K]] (x : PowerSeries 𝓀[Q.K]) :
    Q.frobenius (B.e x) = (B.e (PowerSeries.map (arithmetic 𝓀[F] 𝓀[Q.K]).toRingHom x) : Q.K) := by
  let f := (RationalLie.onIntegers Q.frobenius).toRingHom.comp B.e.toRingHom
  have ht : (f PowerSeries.X : Q.K) = algebraMap F Q.K t := by
    change Q.frobenius (B.e PowerSeries.X) = _
    rw [B.parameter, AlgEquiv.commutes]
  have hc (a : 𝓀[Q.K]) : IsLocalRing.residue _ (f (PowerSeries.C a)) =
      (arithmetic 𝓀[F] 𝓀[Q.K]).toRingHom a := by
    change IsLocalRing.residue _ (RationalLie.onIntegers Q.frobenius (B.e (PowerSeries.C a))) =
      arithmetic 𝓀[F] 𝓀[Q.K] a
    rw [Q.frobenius_residue, B.constant, arithmetic_apply]
  exact congrArg Subtype.val (B.compare _ _ f ht hc x)

end PrimeDescent.UnramifiedStage
end Langlands.Endoscopy.Weighted
