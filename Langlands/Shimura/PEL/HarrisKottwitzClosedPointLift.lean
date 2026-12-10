import Langlands.Global.FinitePlaceSmoothPointLifting
import Langlands.Shimura.PEL.HarrisKottwitzLefschetzResidueFields
import WeilConjectures.AlgebraicGeometry.Sites.StrictlyHenselianLift
import WeilConjectures.ZetaSeries

/-! # Frobenius-equivariant lifts of smooth closed points -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisKottwitz

open _root_.AlgebraicGeometry _root_.CategoryTheory IsDedekindDomain IsLocalRing NumberField
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global.FinitePlaceLifting
open scoped Valued WithZero

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F] [NumberField F] (v : Global.FinitePlace F)

local notation "O" => v.valuationSubringAtPrime F
local notation "Oc" => v.adicCompletionIntegers F
local notation "Fv" => Global.FiniteCompletion F v
local notation "Ω" => AlgebraicClosure Fv
local notation "A" => Langlands.Cohomology.EtaleSmoothProperInertia.localClosureIntegers v
local notation "k" => ResidueField O
local notation "κ" => LocalResidueClosure v
local notation "sp[" φ "]" => Spec.map (CommRingCat.ofHom φ)
local notation "Spec[" T "]" => Spec (CommRingCat.of T)

private theorem specMap_comp {D E H : Type u} [CommRing D] [CommRing E] [CommRing H]
    (φ : D →+* E) (ψ : E →+* H) :
    sp[ψ.comp φ] = sp[ψ] ≫ sp[φ] := by
  rw [← Spec.map_comp]
  rfl

/-- The local Galois action on the spectrum of the valuation ring in the algebraic
closure of the finite-place completion. -/
def localIntegerSpectrumMap (g : LocalGroup v) : Spec[A] ⟶ Spec[A] :=
  sp[(localClosureIntegerAut v g).toRingHom]

/-- The local Galois action on the spectrum of the geometric residue field. -/
def localResidueSpectrumMap (g : LocalGroup v) : Spec[κ] ⟶ Spec[κ] :=
  sp[(localResidueAction v g).toRingHom]

theorem localIntegerSpectrumMap_closedGeometricPoint (g : LocalGroup v) :
    Scheme.closedGeometricPoint A ≫ localIntegerSpectrumMap v g =
      localResidueSpectrumMap v g ≫ Scheme.closedGeometricPoint A := by
  change sp[residue A] ≫ sp[(localClosureIntegerAut v g).toRingHom] =
    sp[(localResidueAction v g).toRingHom] ≫ sp[residue A]
  rw [← specMap_comp, ← specMap_comp, localClosureIntegerAut_comp_residue]

/-- The generic-point inclusion commutes with the maps from a local Galois element. -/
theorem localIntegerSpectrumMap_genericPoint (g : LocalGroup v) :
    sp[(A).subtype] ≫ localIntegerSpectrumMap v g = sp[g.toRingHom] ≫ sp[(A).subtype] := by
  unfold localIntegerSpectrumMap
  rw [← specMap_comp, ← specMap_comp, localClosureIntegerAut_comp_generic]

private def completedIntegersToLocalClosure : Oc →+* A :=
  ((algebraMap Fv Ω).comp (v.adicCompletionIntegers F).subtype).codRestrict
    (A).toSubring fun x => by
      change spectralNorm Fv Ω (algebraMap Fv Ω (x : Fv)) ≤ 1
      rw [spectralNorm_extends, NumberField.FinitePlace.norm_def]
      exact NNReal.coe_le_one.mpr
        ((WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mpr x.2)

private instance : IsLocalHom (completedIntegersToLocalClosure v) := by
  constructor
  intro x hx
  by_contra hn
  have ho : Valued.v (x : Fv) < 1 :=
    (Valuation.mem_maximalIdeal_iff Fv Valued.v).mp hn
  have ha : completedIntegersToLocalClosure v x ∈ maximalIdeal A := by
    apply (Valuation.mem_maximalIdeal_iff Ω (LocalGalois.spectralValuation Fv Ω)).mpr
    change spectralNorm Fv Ω (algebraMap Fv Ω (x : Fv)) < 1
    rw [spectralNorm_extends, NumberField.FinitePlace.norm_def]
    exact_mod_cast
      (WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mpr ho
  exact ha hx

private theorem completedIntegersToLocalClosure_comp :
    (completedIntegersToLocalClosure v).comp (completionMap v) =
      valuationSubringToLocalClosureIntegers v :=
  RingHom.ext fun _ => Subtype.ext rfl

private theorem completedIntegersToLocalClosure_fixed (g : LocalGroup v) :
    (localClosureIntegerAut v g).toRingHom.comp (completedIntegersToLocalClosure v) =
      completedIntegersToLocalClosure v :=
  RingHom.ext fun x => Subtype.ext (g.commutes (x : Fv))

private theorem completedIntegersToLocalClosure_residue :
    (residue A).comp (completedIntegersToLocalClosure v) =
      (localGeometricResidueMap v).comp
        ((completionResidueEquiv v).symm.toRingHom.comp (residue Oc)) := by
  have h : (ResidueField.map (completedIntegersToLocalClosure v)).comp
      (completionResidueEquiv v).toRingHom = localGeometricResidueMap v := by
    ext t
    obtain ⟨x, rfl⟩ := residue_surjective (R := O) t
    change (ResidueField.map (completedIntegersToLocalClosure v))
      (completionResidueEquiv v (residue O x)) = _
    rw [completionResidueEquiv_residue, ResidueField.map_residue]
    change ((residue A).comp ((completedIntegersToLocalClosure v).comp (completionMap v))) x =
      localGeometricResidueMap v (residue O x)
    rw [completedIntegersToLocalClosure_comp, ← localGeometricResidueMap_comp_residue]
    rfl
  ext x
  have hx := DFunLike.congr_fun h ((completionResidueEquiv v).symm (residue Oc x))
  change (ResidueField.map (completedIntegersToLocalClosure v))
    (completionResidueEquiv v ((completionResidueEquiv v).symm (residue Oc x))) = _ at hx
  rw [RingEquiv.apply_symm_apply, ResidueField.map_residue] at hx
  exact hx

private theorem exists_fixed_local_etale_lift {B : Type u} [CommRing B] [Algebra Oc B]
    [Algebra.Etale Oc B] (g : LocalGroup v) (z : Spec[κ] ⟶ Spec[B])
    (hz : z ≫ Spec.algebraMap Oc B =
      Scheme.closedGeometricPoint A ≫ sp[completedIntegersToLocalClosure v])
    (hzg : localResidueSpectrumMap v g ≫ z = z) :
    ∃ b : Spec[A] ⟶ Spec[B],
      b ≫ Spec.algebraMap Oc B = sp[completedIntegersToLocalClosure v] ∧
      Scheme.closedGeometricPoint A ≫ b = z ∧ localIntegerSpectrumMap v g ≫ b = b := by
  have : IsStrictlyHenselianLocalRing A := localClosureIntegers_isStrictlyHenselian v
  have : Etale (Spec.algebraMap Oc B) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.mpr inferInstance)
  obtain ⟨b, ⟨hb, hbz⟩, huniq⟩ :=
    Scheme.existsUnique_lift_of_isStrictlyHenselianLocalRing
      sp[completedIntegersToLocalClosure v] (Spec.algebraMap Oc B) z hz
  refine ⟨b, hb, hbz, huniq _ ⟨?_, ?_⟩⟩
  · rw [Category.assoc, hb]
    change sp[(localClosureIntegerAut v g).toRingHom] ≫ sp[completedIntegersToLocalClosure v] = _
    rw [← specMap_comp, completedIntegersToLocalClosure_fixed]
  · rw [← Category.assoc, localIntegerSpectrumMap_closedGeometricPoint, Category.assoc, hbz, hzg]

local notation "E[" j "]" => FiniteField.galoisExtension k j
local notation "gF[" j "]" => geometricFrobeniusLift v ^ j

private theorem geometricFrobenius_fixes_finite_point {j : ℕ} (hj : j ≠ 0)
    (e : letI := placeClosedResidueAlgebra v; E[j] →ₐ[k] κ) (x : E[j]) :
    localResidueAction v gF[j] (e x) = e x := by
  let : Finite (E[j]) := Module.finite_of_finite k
  let : Fintype (E[j]) := Fintype.ofFinite (E[j])
  have hcard : Fintype.card (E[j]) = residueCardinality v ^ j := by
    rw [← Nat.card_eq_fintype_card, FiniteField.nat_card_galoisExtension k j hj, placeResidueField_card]
  have h : localResidueAction v (gF[j]⁻¹) (e x) = e x := by
    rw [localResidueAction_geometricFrobeniusLift_pow_inv_apply, ← hcard, ← map_pow,
      FiniteField.pow_card]
  have he := congrArg (localResidueAction v gF[j]) h
  simpa only [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] using he.symm

set_option maxHeartbeats 1500000 in
/-- A point of the closed fibre of a smooth place model over the degree-`j`
residue extension lifts to the valuation ring in the algebraic closure of
the finite-place completion. The lift reduces to the point through the
chosen residue-field embedding and is fixed by the `j`-th Frobenius power. -/
theorem exists_equivariant_localPointLift {X : Scheme.{u}} (f : X ⟶ Spec[O]) [Smooth f]
    {j : ℕ} (hj : j ≠ 0) (e : letI := placeClosedResidueAlgebra v; E[j] →ₐ[k] κ)
    (x : Spec[E[j]] ⟶ X)
    (hx : x ≫ f = sp[(algebraMap k (E[j])).comp (residue O)]) :
    letI := placeClosedResidueAlgebra v
    ∃ a : Spec[A] ⟶ X,
      a ≫ f = sp[valuationSubringToLocalClosureIntegers v] ∧
      Scheme.closedGeometricPoint A ≫ a = sp[e.toRingHom] ≫ x ∧
      localIntegerSpectrumMap v gF[j] ≫ a = a := by
  let := placeClosedResidueAlgebra v
  let : Finite (E[j]) := Module.finite_of_finite k
  obtain ⟨B, _, _, _, _, _, _, hetale, π, _, a, hπ, ha, hax⟩ :=
    exists_unramified_smooth_lift v f x hx
  let : Algebra.Etale Oc B := hetale
  let z : Spec[κ] ⟶ Spec[B] := sp[e.toRingHom.comp π]
  have hz : z ≫ Spec.algebraMap Oc B =
      Scheme.closedGeometricPoint A ≫ sp[completedIntegersToLocalClosure v] := by
    change sp[e.toRingHom.comp π] ≫ sp[algebraMap Oc B] =
      sp[residue A] ≫ sp[completedIntegersToLocalClosure v]
    rw [← specMap_comp, ← specMap_comp, RingHom.comp_assoc, hπ,
      completedIntegersToLocalClosure_residue, completedResidueMap]
    exact congrArg (fun h => sp[h]) (RingHom.ext fun t =>
      e.commutes ((completionResidueEquiv v).symm (residue Oc t)))
  have hzg : localResidueSpectrumMap v gF[j] ≫ z = z := by
    change sp[(localResidueAction v gF[j]).toRingHom] ≫ sp[e.toRingHom.comp π] = _
    rw [← specMap_comp]
    exact congrArg (fun h => sp[h]) (RingHom.ext fun t =>
      geometricFrobenius_fixes_finite_point v hj e (π t))
  obtain ⟨b, hb, hbz, hbg⟩ := exists_fixed_local_etale_lift v gF[j] z hz hzg
  refine ⟨b ≫ a, ?_, ?_, by rw [← Category.assoc, hbg]⟩
  · rw [Category.assoc, ha, ← Category.assoc, hb, ← specMap_comp,
      completedIntegersToLocalClosure_comp]
  · rw [← Category.assoc, hbz]
    change sp[e.toRingHom.comp π] ≫ a = _
    rw [specMap_comp, Category.assoc, hax]

end Langlands.Shimura.PEL.HarrisKottwitz
