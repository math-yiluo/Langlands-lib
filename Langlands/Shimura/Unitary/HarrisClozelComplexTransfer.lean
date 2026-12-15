import Langlands.Shimura.Unitary.HarrisClozelComplexFactor
import Langlands.Shimura.Unitary.HarrisClozelBoundedOccurrence
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement
import Langlands.Automorphic.CuspidalBandIrreducibilityProof

/-! # Complex factors through archimedean transfer -/

noncomputable section

open NumberField Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Algebra Langlands.Archimedean Langlands.Automorphic
open Langlands.Shimura.ClozelRealPlace Langlands.Global.CMConjugation
open Langlands.Automorphic.OperatorDeterminantSlice
open Langlands.GroupScheme CategoryTheory
open scoped Classical NumberField TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F : Type} [Field F] [NumberField F] {n r : ℕ}
local notation "CP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

private theorem gl_split (g : AdelicGL F n) :
    ∃ y c, g = AdelicGL.ofInfinite F n y * c ∧
      ∀ z, AdelicGL.ofInfinite F n z * c = c * AdelicGL.ofInfinite F n z := by
  let e := AdelicGL.split F n
  refine ⟨(e g).1, e.symm (1, (e g).2), ?_, fun z => ?_⟩
  · change g = e.symm ((e g).1, 1) * e.symm (1, (e g).2)
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, e.symm_apply_apply]
  · change e.symm (z, 1) * e.symm (1, (e g).2) = e.symm (1, (e g).2) * e.symm (z, 1)
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, one_mul, mul_one]

variable {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A]
  {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Chart" => (InfiniteAdeleRing F ⊗[F] A) ≃ₐ[InfiniteAdeleRing F]
  Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing F)

/-- The division-group inclusion at infinity in the matrix coordinates of a splitting. -/
def divisionInfiniteInclusion (s : Chart) : InfiniteAdelicGL F (r + 1) →* AdelicGroupPoints F Gd :=
  let e := (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
    (CommAlgCat.of F (InfiniteAdeleRing F))).trans (Units.mapEquiv s.toRingEquiv.toMulEquiv)
  (AdelicGroupPoints.ofInfinite F Gd).toMonoidHom.comp e.symm.toMonoidHom

/-- A common closed constituent at infinity transports every bounded local occurrence
simultaneously, using a single splitting of the division algebra at infinity. -/
theorem IsInfiniteTransfer.exists_boundedFactors
    {π : AdelicGL F (r + 1) →* (H →L[ℂ] H)}
    {τ : Representation ℂ (AdelicGroupPoints F Gd) V}
    (h : IsInfiniteTransfer (A := A) π τ)
    (hirr : Langlands.Analysis.IsIrreducibleSubrepresentation (linearRepresentation π) ⊤)
    (hu : ∀ a x, ‖π a x‖ = ‖x‖) :
    ∃ s : Chart, ∀ (inc : ComplexGroup (r + 1) →* InfiniteAdelicGL F (r + 1))
      (P : ComplexGroupRepresentation (r + 1)),
      HasBoundedOccurrence π ((AdelicGL.ofInfinite F (r + 1)).toMonoidHom.comp inc) P.action →
      ∃ J : P.Space →L[ℂ] V, J ≠ 0 ∧ ∀ g x, J (P.action g x) = τ (divisionInfiniteInclusion s (inc g)) (J x) := by
  obtain ⟨s, S, hS, f, hf⟩ := h
  refine ⟨s, fun inc P hP => ?_⟩
  have hi : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y := fun a =>
    (show H →ₗᵢ[ℂ] H from ⟨(π a).toLinearMap, hu a⟩).inner_map_map
  obtain ⟨J, hn, hj⟩ := hP.inside_subspace gl_split
    (fun Q hc hs => hirr.2.2.2 Q le_top hc hs) hi S.toSubmodule hS.1 hS.2.1
    (fun g _ hx => S.apply_mem_toSubmodule g hx)
  let i : S.toSubmodule →ₗᵢ[ℂ] V := ⟨f.toLinearMap, hf.norm_map_of_map_zero (map_zero f)⟩
  refine ⟨i.toContinuousLinearMap.comp J, ?_, fun g x => ?_⟩
  · intro he
    apply hn
    ext1 x
    apply i.injective
    rw [zero_apply, map_zero]
    exact DFunLike.congr_fun he x
  · have he : J (P.action g x) = S.toRepresentation (inc g) (J x) := Subtype.ext (hj g x)
    change f (J (P.action g x)) = _
    rw [he]
    exact LinearMap.congr_fun (f.isIntertwining' (inc g)) (J x)

variable [IsTotallyComplex F] [IsCMField F] [CompactSpace (AdeleQuotient F)]
attribute [local instance] placeEnvelopingRationalAddCommGroup placeEnvelopingContinuousAddCommGroup
  placeEnvelopingSmoothAddCommGroup placeEnvelopingFormsAddCommGroup placeEnvelopingStableAddCommGroup
  OperatorRealization.placeEnvelopingSpaceAddCommGroup

/-- All complex factors of the specified weight occur on the division side of the
archimedean transfer, in the coordinates of one splitting at infinity. -/
theorem IsInfiniteTransfer.exists_complexFactors (S : CuspidalOperatorRealization F r)
    (hs : S.isoClass.IsConjugateSelfDual)
    {wt : EmbeddingIndex F → Fin (r + 1) → ℤ} {ψ : EnvelopingCenter F (r + 1) →ₐ[ℂ] ℂ}
    (ha : ∀ j, StrictAnti (wt j))
    (hψ : IsHighestWeightCharacter F (r + 1) (fun j i => (wt j i : ℂ)) ψ)
    (hS : S.realization.HasInfinitesimalCharacter ψ)
    (χ : IdeleClassGroup (𝓞 F) F →ₜ* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hSχ : S.realization.HasCentralCharacter χ) (b : S.realization.UnitaryForm)
    (hb : ComputesBandInnerProduct S.realization b)
    {τ : Representation ℂ (AdelicGroupPoints F Gd) V}
    (h : IsInfiniteTransfer (A := A) (adelicCompletion S χ hχ hSχ b hb).action τ) :
    ∃ s : Chart, ∀ (v : CP) (c : Bool), ∃ P : ComplexGroupRepresentation (r + 1),
      HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight (complexCoefficientAt wt v c)) ∧
      ∃ J : P.Space →L[ℂ] V, J ≠ 0 ∧ ∀ g x, J (P.action g x) =
        τ (divisionInfiniteInclusion s (complexPlaceCoordinate v c g)) (J x) := by
  refine (h.exists_boundedFactors (adelicCompletion_irreducible S χ hχ hSχ b hb)
    (adelicCompletion_norm S χ hχ hSχ b hb)).elim fun s hfac => ⟨s, fun v c => ?_⟩
  refine (exists_complexFactor S hs ha hψ hS χ hχ hSχ b hb v c).elim fun P hp => ?_
  let _ := P.irreducible.1
  refine ⟨P, hp.1, hfac (complexPlaceCoordinate v c) P ?_⟩
  exact hp.2.elim fun f hf => HasBoundedOccurrence.of_isometry f hf

end Langlands.Shimura.HarrisClozel
