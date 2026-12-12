import Langlands.Algebra.FiniteCenterProjector
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.CompactCartanFullSlice
import Langlands.Representation.RealReductive.DiscreteSeriesParameter
import Langlands.Representation.RealReductive.HarishChandraAdmissibility
import Langlands.Representation.RealReductive.TensorHarishChandraCenter
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # The central projector for a tensoring image -/

noncomputable section

set_option autoImplicit false

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping Langlands.Archimedean
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {δ π F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]

local notation "K" => R.maximalCompact
local notation "L" => R.complexLieAlgebra
local notation "V" => harishChandraSpace R δ.toFrechet
local notation "T" => F.tensorFiniteDimensional π
local notation "H" => harishChandraSpace R (HilbertRepresentation.toFrechet T)
local notation "ρT" => harishChandraKAction R (HilbertRepresentation.toFrechet T)
local notation "dT" => harishChandraLieAction R (HilbertRepresentation.toFrechet T)
local notation "Z" => R.envelopingCenter
local notation "C" => harishChandraCenterAction R (HilbertRepresentation.toFrechet T)

/-- A central element acting on the Hilbert tensor's Harish-Chandra space as a projector
onto a tensoring image. Its character values distinguish the chosen block from a finite
family of comparison characters. -/
structure TensoringCharacterProjector {ι : Type i}
    (ρδ : Representation ℂ K V) (dδ : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (χ : Z →ₐ[ℂ] ℂ) (ψ : ι → Z →ₐ[ℂ] ℂ) where
  embedding : V →ₗ[ℂ] H
  injective : Function.Injective embedding
  compact_intertwines : ∀ k x, embedding (ρδ k x) = ρT k (embedding x)
  lie_intertwines : ∀ X x, embedding (dδ X x) = dT X (embedding x)
  centerElement : Z
  idempotent : IsIdempotentElem (C centerElement)
  range_eq : LinearMap.range embedding = LinearMap.range (C centerElement)
  character_eq_one : χ centerElement = 1
  comparison_eq_zero : ∀ j, ψ j ≠ χ → ψ j centerElement = 0
  admissible_image : IsAdmissibleLC δ.action K
  admissible_tensor : IsAdmissibleLC (T).action K

variable
  {ρδ : Representation ℂ R.maximalCompact (harishChandraSpace R δ.toFrechet)}
  {dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R δ.toFrechet)}
  {ρπ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
  {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)}

set_option backward.isDefEq.respectTransparency false in
private theorem map_generalizedEigenspace
    (hadm : IsAdmissibleLC π.action K)
    (hπ : IsHarishChandraModuleOf R π.toFrechet ρπ dπ)
    (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF) (χ : Z → ℂ) :
    (generalizedEigenspace (tensorLieAction dπ dF) χ).map
        (tensorHarishChandraEquiv hπ hF hadm).toLinearMap = generalizedEigenspace dT χ := by
  let e : _ ≃ₗ[ℂ] H := tensorHarishChandraEquiv hπ hF hadm
  have hmem (x : _) : e x ∈ generalizedEigenspace dT χ ↔
      x ∈ generalizedEigenspace (tensorLieAction dπ dF) χ := by
    simp only [mem_generalizedEigenspace]
    have he (z : Z) (n : ℕ) (x : _) :
        ((envelopingAction dT z.val - χ z • 1) ^ n) (e x) =
          e (((envelopingAction (tensorLieAction dπ dF) z.val - χ z • 1) ^ n) x) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
          map_smul]
        have h := envelopingAction_intertwine (tensorLieAction dπ dF) dT e.toLinearMap
          (tensorHarishChandraEquiv_lie hπ hF hadm) z.val
          (((envelopingAction (tensorLieAction dπ dF) z.val - χ z • 1) ^ n) x)
        rw [LinearEquiv.coe_coe] at h
        rw [h]
    constructor <;> intro hx z <;> obtain ⟨n, hn⟩ := hx z <;> refine ⟨n, ?_⟩
    · apply e.injective
      simpa only [map_zero, ← he z n x] using hn
    · simp only [he z n x, hn, map_zero]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).2 hx
  · intro hy
    refine ⟨e.symm y, (hmem _).1 ?_, e.apply_symm_apply y⟩
    rwa [e.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- A finitely generated admissible Harish-Chandra module has finite center image
on its finite-dimensional Hilbert tensor, giving the primary projector. -/
theorem nonempty_tensoringCharacterProjector_of_moduleFinite [ConnectedSpace G]
    {ι : Type i} [Finite ι] (hadm : IsAdmissibleLC π.action K)
    (hgen : letI := representationModule dπ
      Module.Finite (UniversalEnvelopingAlgebra ℂ L) (harishChandraSpace R π.toFrechet))
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ)
    (hπ : IsHarishChandraModuleOf R π.toFrechet ρπ dπ)
    (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)
    (χ : Z →ₐ[ℂ] ℂ) (ψ : ι → Z →ₐ[ℂ] ℂ)
    (himage : IsTensoringImage («K» := ↥K) («L» := L) («V» := ↥V)
      (X := ↥(harishChandraSpace R π.toFrechet)) (F := ↥(harishChandraSpace R F.toFrechet))
      ρδ dδ ρπ dπ ρF dF (fun z => χ z)) :
    Nonempty (TensoringCharacterProjector (R := R) (δ := δ) (π := π) (F := F) ρδ dδ χ ψ) := by
  have hc : FiniteDimensional ℂ (C).range :=
    finiteDimensional_range_tensorHarishChandraCenterAction
      (R := R) (π := π) (F := F) hπ hF hadm hgen
  obtain ⟨p, hp, hχ, hrp, hψ⟩ :=
    exists_characterProjector_of_finiteDimensional_range (k := ℂ)
      (A := ↥(Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L))) («V» := H) C χ ψ hc
  obtain ⟨A, hA, hAK, hAL, hrA⟩ := himage
  let e := tensorHarishChandraEquiv hπ hF hadm
  let B : ρδ.IntertwiningMap ρT :=
    { toLinearMap := e.toLinearMap.comp A
      isIntertwining' := fun k => LinearMap.ext fun x =>
        (congrArg e (hAK k x)).trans (tensorHarishChandraEquiv_compact hπ hF hadm k (A x)) }
  have hB : Function.Injective B := e.injective.comp hA
  have hBt : ∀ X x, B (dδ X x) = dT X (B x) := fun X x =>
    (congrArg e (hAL X x)).trans (tensorHarishChandraEquiv_lie hπ hF hadm X (A x))
  have hrB : LinearMap.range B.toLinearMap = LinearMap.range (C p) := by
    change LinearMap.range (e.toLinearMap.comp A) = _
    rw [LinearMap.range_comp, hrA, map_generalizedEigenspace hadm hπ hF]
    exact hrp.symm
  have hadmt := F.isAdmissible_tensorFiniteDimensional π K hadm
  have hK : IsAdmissibleGKModule ρT := finiteDimensional_gkIntertwiners R (T).toFrechet
    hadmt fun _ _ => rfl
  exact ⟨⟨B.toLinearMap, hB, B.isIntertwining, hBt, p, hp, hrB, hχ, hψ,
    isAdmissibleLC_of_admissible_harishChandra R δ.toFrechet hδ.1 (hK.of_injective B hB), hadmt⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The discrete-series module gives the primary projection on its finite
Hilbert tensor. -/
theorem nonempty_tensoringCharacterProjector [ConnectedSpace G] {ι : Type i} [Finite ι]
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ}
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] {μ : MeasureTheory.Measure R.zeroGroup}
    (hdisc : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π)
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ)
    (hπ : IsHarishChandraModuleOf R π.toFrechet ρπ dπ)
    (hF : IsHarishChandraModuleOf R F.toFrechet ρF dF)
    (χ : Z →ₐ[ℂ] ℂ) (ψ : ι → Z →ₐ[ℂ] ℂ)
    (himage : IsTensoringImage («K» := ↥K) («L» := L) («V» := ↥V)
      (X := ↥(harishChandraSpace R π.toFrechet)) (F := ↥(harishChandraSpace R F.toFrechet))
      ρδ dδ ρπ dπ ρF dF (fun z => χ z)) :
    Nonempty (TensoringCharacterProjector (R := R) (δ := δ) (π := π) (F := F) ρδ dδ χ ψ) := by
  have hunit : π.IsUnitary := fun g => hdisc.2.2.2.2.2.1.1 ⟨g, by
    rw [R.zeroGroup_eq_top_of_isCompactCartan hdisc.1]
    trivial⟩
  have hadm : IsAdmissibleLC π.action K :=
    R.isAdmissible_of_isIrreducible_isUnitary π hdisc.2.2.2.2.1 hunit
  have hirrModule : IsIrreducibleGKModule ρπ dπ :=
    (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule hadm hπ).mp hdisc.2.2.2.2.1
  exact nonempty_tensoringCharacterProjector_of_moduleFinite hadm
    (moduleFinite_of_isIrreducibleGKModule hπ.2.2 hirrModule) hδ hπ hF χ ψ himage

end Langlands.RealReductive
