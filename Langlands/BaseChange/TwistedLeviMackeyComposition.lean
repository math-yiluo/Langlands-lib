import Langlands.BaseChange.TwistedLeviMackeyEndomorphism
import Langlands.BaseChange.TwistedLeviMackeyInducedTrace

/-! # Composition of the descent operators on the proper induction span -/

noncomputable section

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F] {E : Type v} [Field E] [Algebra F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E]
  [IsModuleTopology F E] {n : ℕ} {B : BlockShape n}
  [∀ D : BlockShape n, MeasurableSpace (D.Levi E)]
  [∀ D : BlockShape n, BorelSpace (D.Levi E)]
  [∀ D : BlockShape n, T2Space (D.Levi E)]
  [∀ D : BlockShape n, LocallyCompactSpace (D.Levi E)]
  [∀ D : BlockShape n, TotallyDisconnectedSpace (D.Levi E)]
  (σ : E ≃ₐ[F] E) (μs : ∀ D : BlockShape n, Measure (D.Levi E))
  [∀ D, (μs D).IsHaarMeasure]
  {CT : ∀ C : ProperRefinement E B,
    SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.1.Levi E)}
  {L : ∀ C : ProperRefinement E B,
    SchwartzBruhat (C.1.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)}
  (hCT : ∀ C, IsLeviInductionTransfer.{u, v, z} σ B (μs B) C.1 (μs C.1) (CT C))
  (hL : ∀ C : ProperRefinement E B,
    IsLeviJacquetTransfer.{u, v, z} σ C.2.1 (μs B) (μs C.1) (L C))

local notation "Dist" => Distribution (B.Levi E)
local notation "Ind[" B "," C "]" Ξ =>
  smoothInduced (relParabolic E B C) (MonoidHom.comp Ξ (relProjection E B C))

include hCT hL

/-- On an induced generator, descent to `D` followed by descent to `C` is the sum of
the descents to the source refinements of the geometric expansion. -/
private theorem relInduced_comp_comp_eq_sum
    (C D : ProperRefinement E B) {b : ℕ} {R : Fin b → BlockRefinement D.1}
    (hGeo : HasLeviDescentGeometricExpansion.{u, v, max v z} σ (μs B) C D
      (L C ∘ₗ CT C) R)
    {A : BlockShape n} (hAB : A.parabolic E ≤ B.parabolic E)
    {X : Type z} [AddCommGroup X] [Module ℂ X]
    (Ξ : Representation ℂ (A.Levi E) X) (hΞ : IsAdmissible Ξ) (hΞirr : Ξ.IsIrreducible)
    (a : Ξ.Equiv (Ξ.comp (leviAut σ A).toMonoidHom)) (hI : IsAdmissible (Ind[B,A] Ξ)) :
    (relativeInducedDistribution (B := B) σ (μs B) Ξ a hI ∘ₗ (L D ∘ₗ CT D)) ∘ₗ
        (L C ∘ₗ CT C) =
      ∑ i, relativeInducedDistribution (B := B) σ (μs B) Ξ a hI ∘ₗ
        (L (D.further (R i)) ∘ₗ CT (D.further (R i))) := by
  classical
  let Y : Type (max v z) :=
    SmoothFunctions (relParabolic E B A) (Ξ.comp (relProjection E B A))
  let ρ : Representation ℂ (B.Levi E) Y := Ind[B,A] Ξ
  let aρ : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom) := relInducedSigmaIntertwiner σ B A Ξ a
  let d : Dist := twistedDistribution (μs B) ρ hI aρ.toLinearMap
  change (d ∘ₗ (L D ∘ₗ CT D)) ∘ₗ (L C ∘ₗ CT C) =
    ∑ i, d ∘ₗ (L (D.further (R i)) ∘ₗ CT (D.further (R i)))
  have hΞlen : (SmoothRep.of Ξ hΞ.1).HasFiniteLength :=
    SmoothRep.hasFiniteLength_of_isIrreducible (A := SmoothRep.of Ξ hΞ.1) hΞirr
  have hρlen : (SmoothRep.of ρ hI.1).HasFiniteLength :=
    relInduced_finiteLength.{v, z} hAB Ξ hΞ.1 hΞlen
  let J : Representation ℂ (D.1.Levi E) (RelJacquetModule D.1 ρ) := relJacquet D.2.1 ρ
  let aJ : J.Equiv (J.comp (leviAut σ D.1).toMonoidHom) :=
    relJacquetSigmaIntertwiner σ D.2.1 aρ
  obtain ⟨hJ, hJlen, hIJ, h1⟩ :=
    twistedDistribution_comp_leviTransfers.{u, v, z, max v z} σ (μs B) (μs D.1) D.2.1
      (hCT D) (hL D) ρ hI hρlen aρ
  change IsAdmissible J at hJ
  change (SmoothRep.of J hJ.1).HasFiniteLength at hJlen
  change IsAdmissible (Ind[B,D.1] J) at hIJ
  change d ∘ₗ (L D ∘ₗ CT D) = relativeInducedDistribution σ (μs B) J aJ hIJ at h1
  obtain ⟨hF, h2⟩ := hGeo.trace_sum (RelJacquetModule D.1 ρ) J hJ hJlen aJ hIJ
  change relativeInducedDistribution σ (μs B) J aJ hIJ ∘ₗ (L C ∘ₗ CT C) =
    ∑ i, relativeInducedDistribution σ (μs B) (relJacquet (D.further_le (R i)) J)
      (relJacquetSigmaIntertwiner σ (D.further_le (R i)) aJ) (hF i) at h2
  have h3 (i : Fin b) :
      relativeInducedDistribution σ (μs B) (relJacquet (D.further_le (R i)) J)
          (relJacquetSigmaIntertwiner σ (D.further_le (R i)) aJ) (hF i) =
        d ∘ₗ (L (D.further (R i)) ∘ₗ CT (D.further (R i))) := by
    let S := D.further (R i)
    obtain ⟨hK, _, hIK, h4⟩ :=
      twistedDistribution_comp_leviTransfers.{u, v, z, max v z} σ (μs B) (μs S.1) S.2.1
        (hCT S) (hL S) ρ hI hρlen aρ
    change IsAdmissible (Ind[B,S.1] (relJacquet ((D.further_le (R i)).trans D.2.1) ρ))
      at hIK
    change d ∘ₗ (L S ∘ₗ CT S) =
      relativeInducedDistribution σ (μs B) (relJacquet ((D.further_le (R i)).trans D.2.1) ρ)
        (relJacquetSigmaIntertwiner σ ((D.further_le (R i)).trans D.2.1) aρ) hIK at h4
    exact (relativeInducedDistribution_jacquet_transitivity σ (μs B) D.2.1
      (D.further_le (R i)) ρ aρ (hF i) hIK).trans h4.symm
  rw [h1, h2]
  exact Finset.sum_congr rfl fun i _ => h3 i

/-- The composition of two descent operators is the sum of the descent operators for
the source refinements of the geometric expansion. -/
theorem leviDescent_mul_eq_sum
    (C D : ProperRefinement E B) {b : ℕ} {R : Fin b → BlockRefinement D.1}
    (hGeo : HasLeviDescentGeometricExpansion.{u, v, max v z} σ (μs B) C D
      (L C ∘ₗ CT C) R) :
    let U := leviProperInducedSpan.{u, v, z} σ B (μs B)
    ∀ T : ProperRefinement E B → Module.End ℂ U,
      (∀ C' (y : U), (T C' y : Dist) = (y : Dist) ∘ₗ (L C' ∘ₗ CT C')) →
      T C * T D = ∑ i, T (D.further (R i)) := by
  intro U T hT
  let φ : Dist →ₗ[ℂ] Dist :=
    LinearMap.lcomp ℂ ℂ (L C ∘ₗ CT C) ∘ₗ LinearMap.lcomp ℂ ℂ (L D ∘ₗ CT D)
  let ψ : Dist →ₗ[ℂ] Dist :=
    ∑ i, LinearMap.lcomp ℂ ℂ (L (D.further (R i)) ∘ₗ CT (D.further (R i)))
  have hψ (d : Dist) : ψ d = ∑ i, d ∘ₗ (L (D.further (R i)) ∘ₗ CT (D.further (R i))) :=
    LinearMap.sum_apply _ _ _
  have hspan : U ≤ LinearMap.ker (φ - ψ) := by
    apply Submodule.span_le.mpr
    rintro d ⟨A, hAB, _, X, iAdd, iMod, Ξ, hΞ, hΞirr, a, hI, rfl⟩
    change φ _ - ψ _ = 0
    rw [sub_eq_zero, hψ]
    exact relInduced_comp_comp_eq_sum σ μs hCT hL C D hGeo hAB Ξ hΞ hΞirr a hI
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx : φ (x : Dist) - ψ (x : Dist) = 0 := hspan x.2
  rw [sub_eq_zero, hψ] at hx
  change (T C (T D x) : Dist) = ((∑ i, T (D.further (R i))) x : Dist)
  rw [LinearMap.sum_apply, Submodule.coe_sum, hT, hT]
  simp only [hT]
  exact hx

/-- Compositions of descent operators lie in the span of the descent operators. -/
theorem leviDescent_mul_mem_span
    (C D : ProperRefinement E B) {b : ℕ} {R : Fin b → BlockRefinement D.1}
    (hGeo : HasLeviDescentGeometricExpansion.{u, v, max v z} σ (μs B) C D
      (L C ∘ₗ CT C) R) :
    let U := leviProperInducedSpan.{u, v, z} σ B (μs B)
    ∀ T : ProperRefinement E B → Module.End ℂ U,
      (∀ C' (y : U), (T C' y : Dist) = (y : Dist) ∘ₗ (L C' ∘ₗ CT C')) →
      T C * T D ∈ Submodule.span ℂ (Set.range T) := by
  intro U T hT
  rw [leviDescent_mul_eq_sum σ μs hCT hL C D hGeo T hT]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨D.further (R i), rfl⟩

end Langlands.BaseChange.TwistedLeviPaleyWiener
