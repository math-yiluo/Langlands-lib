import Langlands.Shimura.Unitary.HarrisClozelUnitaryDual
import Langlands.Shimura.Unitary.HarrisClozelFixedLines

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Correspondence Langlands.Unramified Langlands.Hecke
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData
open SatakeAlgebra

variable {K : Type} [Field K] [NumberField K] {r p : ℕ} [Fact p.Prime]
local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove K P
local notation "I" => Fin (r + 1)
local notation "L" => LinearPoints K (r + 1) p
local notation "J" => linearLevel K (r + 1) p
local notation "F[" w "]" => CompletionPadic.padicField (K := K) (w : W).1
local notation "R" => reversalMatrix (K := K) (n := r + 1) (p := p)

/-- The compact open level used to invert rational tests on the linear group. -/
abbrev linearCompactLevel (K : Type) [Field K] [NumberField K] (r p : ℕ) [Fact p.Prime] :
    CompactOpenLevel (LinearPoints K (r + 1) p) :=
  ⟨⟨linearLevel K (r + 1) p, linearLevel_isOpen K (r + 1) p⟩, linearLevel_isCompact K (r + 1) p⟩

theorem linearDual_hecke (a : LevelHeckeAlgebra ℚ J) (x : L) :
    a.1 (linearDual x : L ⧸ J) = a.1 ((x⁻¹ : L) : L ⧸ J) := by
  choose k l h using fun w : W =>
    sphericalInverseTranspose_mem_doubleCoset_inv F[w] r (completionProjection w x)
  let e := MulEquiv.piUnits (M := fun v : W => Matrix I I F[v].Carrier)
  let y : L := e.symm (fun w => (k w).1)
  let z : L := e.symm (fun w => (l w).1)
  have hy : y ∈ J := (mem_linearLevel_iff_completion _).mpr fun w => (k w).2
  have hz : z ∈ J := (mem_linearLevel_iff_completion _).mpr fun w => (l w).2
  have he : linearDual x = R * (y * x⁻¹ * z) * R := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    funext w i j
    rw [reversalMatrix_mul]
    have hw := h w
    rw [← map_inv] at hw
    exact congrArg (fun g : GeneralLinear (r + 1) F[w].Carrier => g.val i.rev j.rev) hw
  rw [he, level_biInvariant a reversalMatrix_mem reversalMatrix_mem, level_biInvariant a hy hz]

variable {E A : Type} [Field E] [NumberField E] [IsTotallyReal E] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [DivisionRing A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A (r + 1)}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
  (hp : IsUnramifiedAt (rationalPrimePlace p) K) (B : UnitarySphericalBaseChange c)

local notation "U" => UnitaryPoints p D
local notation "H" => unitaryLevel c
local notation "HU" => (⟨unitaryLevelOpenSubgroup c, unitaryLevel_isCompact c⟩ : CompactOpenLevel U)
local notation "ν" => unitaryChartValuation c hp
local notation "Λ" => unitaryCocharacters E K P (r + 1)
local notation "u" => (unitaryIwasawaExponents c hp).exponent
local notation "l" => (linearIwasawaExponents hp (n := r + 1)).exponent

theorem unitaryExponentSum_injective : Function.Injective
    (fun a : LevelHeckeAlgebra ℚ H => a.1.mapDomain u) := by
  intro a b hab
  have he : a.1.mapDomain (ν).coset = b.1.mapDomain (ν).coset := by
    apply Finsupp.mapDomain_injective unitaryExponentHom_injective
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact hab
  apply (unitaryCartanDatum c hp).satake_injective ℚ
  have h := congrArg (Finsupp.linearCombination ℚ (fun x : Λ =>
    AddMonoidAlgebra.single x (1 : ℚ))) he
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain] at h
  exact h

theorem transfer_exponentSum (a : LevelHeckeAlgebra ℚ J) :
    (B.hom a).1.mapDomain u = (a.1.mapDomain l).mapDomain (normExponents E) := by
  have h := congrArg (Finsupp.mapDomain (unitaryExponentHom (E := E) (K := K)
    (p := p) (n := r + 1))) (unitaryBaseChange_mapDomain c hp B a)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp] at h
  rw [← Finsupp.mapDomain_comp]
  exact h

include hp in
theorem transfer_inversion (a : LevelHeckeAlgebra ℚ J) :
    B.hom (heckeInversion ℚ (linearCompactLevel K r p) a) = heckeInversion ℚ HU (B.hom a) := by
  have hl := mapDomain_dual linearDual linearDual_involutive linearDual_mem l dualExponent
    (linearDual_exponent (linearIwasawaExponents hp)) a
    (heckeInversion ℚ (linearCompactLevel K r p) a) (fun x => by
      rw [heckeInversion_apply, ← map_inv, linearDual_hecke, inv_inv])
  have hu := mapDomain_dual (unitaryDual c) (unitaryDual_involutive c) (unitaryDual_mem c) u
    dualExponent (unitaryDual_exponent c (unitaryIwasawaExponents c hp)) (B.hom a)
    (heckeInversion ℚ HU (B.hom a)) (fun x => by
      rw [heckeInversion_apply, ← map_inv, unitaryDual_hecke c hp, inv_inv])
  apply unitaryExponentSum_injective c hp
  dsimp only
  rw [transfer_exponentSum c hp B, hl, hu, transfer_exponentSum c hp B]
  generalize a.1.mapDomain l = b₀
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext b w i
  simp only [Function.comp_apply, dualExponent, normExponents]
  ring

include hp in
theorem transferCharacter_inv (m : Measure U) [m.IsHaarMeasure]
    (χ : HeckeAlgebra.Corner m (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c) →ₐ[ℂ] ℂ)
    (hχ : ∀ a, χ (star a) = starRingEnd ℂ (χ a)) (a : LevelHeckeAlgebra ℚ J) :
    transferCharacter c B m χ (heckeInversion ℚ (linearCompactLevel K r p) a) =
      starRingEnd ℂ (transferCharacter c B m χ a) := by
  change rationalCharacter (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c) m χ
    (B.hom (heckeInversion ℚ (linearCompactLevel K r p) a)) = _
  rw [transfer_inversion c hp B]
  exact rationalCharacter_inv _ _ m χ hχ (B.hom a)

end Langlands.Shimura.HarrisClozel
