import Langlands.Shimura.PEL.HarrisKottwitzCrystalPolarizationLiftStatement
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFramePolarization
import Langlands.AbelianScheme.PolarizedFiniteLevel.CMActionComparison
import Langlands.AbelianScheme.PolarizedFiniteLevel.PrimeToPPolarizationPullback
import Langlands.AbelianScheme.HomFiniteFreeFieldProof
import Langlands.AbelianScheme.PDivisibleGroupPrimeLocalReflectionProof
import Langlands.Geometry.FormalGroup.DieudonneIntegralReflectionProof

/-! # Lifting a rational polarization from the Witt lattice -/

open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  {P : Prerequisites.{0}} {B : AbelianScheme (Spec (CommRingCat.of k))}
  {Y : DualWitness B}

local notation "W" => WittVector p k

private theorem homPToHom0_injective_field (p : ℕ) [Fact p.Prime]
    (A C : AbelianScheme (Spec (CommRingCat.of k))) : Function.Injective (homPToHom0 p A C) := by
  let := (homFiniteFreeField k A C).1
  exact Module.Flat.rTensor_preserves_injective_linearMap
    (PrimeLocalIntegers.toRat p).toAddMonoidHom.toIntLinearMap
    (PrimeLocalIntegers.toRat_injective (p := p))

/-- A localized isomorphism in the rational polarization cone has a
prime-to-`p` isogeny numerator which is an actual polarization. -/
private theorem polarization_of_localIso [CharP k p] [IsAlgClosed k]
    (ν : HomP p B (Y.dual P)) (hν : IsPrimeToPQuasiIsogeny p ν)
    (hμ : Y.IsRationalPolarization P (homPToHom0 p _ _ ν)) :
    Y.IsPrimeToPPolarization P p ν := by
  have hu (n : GroupScheme.Tate.Index (fun m => m.Coprime p)) :
      IsUnit (n.val : Γ(Spec (CommRingCat.of k), ⊤)) := by
    have hn : (n.val : k) ≠ 0 := by
      rw [ne_eq, CharP.cast_eq_zero_iff k p]
      exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp n.property.2.symm
    simpa using hn.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let e := primeToPIsogenyPresentationOfAway hu (𝟙 (Spec (CommRingCat.of k))) hν
  refine ⟨hν, e.denominator, e.numerator, e.coprime, ?_, e.isogeny, e.relation⟩
  obtain ⟨d, f, hd, hf, he⟩ := hμ
  have hN : (0 : ℚ) < e.denominator := by
    exact_mod_cast Nat.pos_of_ne_zero (PrimeLocalIntegers.ne_zero_of_coprime p e.coprime)
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  apply Y.isPolarization_of_positive_rational_multiple P hf (div_pos hN hd')
  have hr := congrArg (homPToHom0 p B (Y.dual P)) e.relation
  rw [homPToHom0_smul, homPToHom0_homToHomP, map_natCast] at hr
  rw [he, smul_smul, div_mul_cancel₀ _ hd'.ne', hr]

private theorem lift_of_pull_integral
    (Δ : VirtualDieudonne p k) {A C : AbelianScheme (Spec (CommRingCat.of k))}
    (f : Hom0 A C)
    (h : letI := Δ.charP
         letI := Δ.perfect
         ∀ x : (Δ.realization.obj (C.pDivisibleGroup p)).X,
           ∃ y : (Δ.realization.obj (A.pDivisibleGroup p)).X,
             Δ.pull p k A C f (1 ⊗ₜ[W] x) = 1 ⊗ₜ[W] y) :
    ∃ g : HomP p A C, homPToHom0 p _ _ g = f := by
  let := Δ.charP
  let := Δ.perfect
  obtain ⟨u, hu⟩ := DieudonneRealization.exists_ofHom_of_rationalMap_integral
    Δ.realization (virtualTowerMap p k (X := A) (Y := C) f) h
  exact pDivisibleGroupPrimeLocalReflection p k A C f u hu

private theorem pull_id (Δ : VirtualDieudonne p k) (A : AbelianScheme (Spec (CommRingCat.of k))) :
    letI := Δ.charP
    letI := Δ.perfect
    Δ.pull p k A A (id0 A) = LinearMap.id := by
  let := Δ.charP
  let := Δ.perfect
  rw [← homToHom0_id, Δ.pull_ofHom, CategoryTheory.Functor.map_id,
    Δ.realization.map_id, LinearMap.baseChange_id]

/-- A rational polarization whose frame operator identifies the integral dual with
its target lattice is the rationalization of a prime-to-`p` polarization. -/
theorem crystalPolarizationLift : CrystalPolarizationLiftStatement := by
  intro p _ k _ _ P B Y Δ i μ hμ hlat
  let := Δ.charP
  let := Δ.perfect
  obtain ⟨g, hμg, hgμ⟩ := Y.exists_inverse_of_isRationalPolarization P hμ
  have hμ' : ∃ ν : HomP p B (Y.dual P), homPToHom0 p _ _ ν = μ := by
    apply lift_of_pull_integral Δ
    intro x
    obtain ⟨l, rfl⟩ := (weilDualLift (Δ := Δ) i).surjective x
    have h := (hlat (Module.Dual.baseChange (FractionRing (WittVector p k)) l)).mp
      ((dual_baseChange_iff _ _).mp ⟨l, rfl⟩)
    simp only [frameOperator, LinearMap.comp_apply, LinearEquiv.coe_coe, extendDualLift_baseChange] at h
    exact h
  have hg' : ∃ v : HomP p (Y.dual P) B, homPToHom0 p _ _ v = g := by
    apply lift_of_pull_integral Δ
    intro x
    obtain ⟨φ, hφ⟩ := (frameOperator_bijective (Δ := Δ) i μ hμ).surjective (1 ⊗ₜ[WittVector p k] x)
    obtain ⟨l, rfl⟩ := (dual_baseChange_iff _ φ).mpr ((hlat φ).mpr ⟨x, hφ⟩)
    refine ⟨weilDualLift (Δ := Δ) i l, ?_⟩
    rw [← hφ, frameOperator, LinearMap.comp_apply, ← LinearMap.comp_apply (Δ.pull p k _ _ g),
      ← Δ.pull_comp, hgμ, pull_id, LinearMap.id_apply, LinearEquiv.coe_coe, extendDualLift_baseChange]
  obtain ⟨ν, hν⟩ := hμ'
  obtain ⟨v, hv⟩ := hg'
  have hiso : IsPrimeToPQuasiIsogeny p ν := by
    refine IsPrimeToPQuasiIsogeny.of_compP (g := v) ?_ ?_
    · apply homPToHom0_injective_field p
      rw [homPToHom0_compP, hν, hv, hμg, homPToHom0_idP]
    · apply homPToHom0_injective_field p
      rw [homPToHom0_compP, hv, hν, hgμ, homPToHom0_idP]
  exact ⟨ν, polarization_of_localIso ν hiso (hν.symm ▸ hμ), hν⟩

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum
