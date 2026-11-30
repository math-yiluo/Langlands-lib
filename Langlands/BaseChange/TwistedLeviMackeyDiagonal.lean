import Langlands.BaseChange.TwistedLeviMackeyInducedTrace
import Langlands.BaseChange.TwistedLeviMackeyTraceTransfer

/-! # The action of descent on the block-length filtration -/

noncomputable section

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric HarmonicAnalysis Induction MeasureTheory

universe u v z

variable {E : Type v} [Field E] {n : ℕ} {B : BlockShape n}

/-- The number of cells whose intersection is the entire source Levi, viewed as a
scalar on the induced traces. -/
def leviDescentMultiplicity (D : ProperRefinement E B) {b : ℕ}
    (R : Fin b → BlockRefinement D.1) : ℂ := by
  classical
  exact ↑(Finset.univ.filter fun i => D.further (R i) = D).card

variable {F : Type u} [Field F] [TopologicalSpace F] [Algebra F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CharZero E]
  [IsModuleTopology F E]
  [∀ D : BlockShape n, MeasurableSpace (D.Levi E)]
  [∀ D : BlockShape n, BorelSpace (D.Levi E)]
  [∀ D : BlockShape n, T2Space (D.Levi E)]
  [∀ D : BlockShape n, LocallyCompactSpace (D.Levi E)]
  [∀ D : BlockShape n, TotallyDisconnectedSpace (D.Levi E)]
  (σ : E ≃ₐ[F] E) (μs : ∀ D : BlockShape n, Measure (D.Levi E))
  [∀ D, (μs D).IsHaarMeasure]

local notation "Dist" => Distribution (B.Levi E)
local notation "Ind[" B "," C "]" Ξ =>
  smoothInduced (relParabolic E B C) (MonoidHom.comp Ξ (relProjection E B C))

omit [CharZero E] in
/-- The identity cell gives a positive multiplicity for descent to the source itself. -/
theorem leviDescentMultiplicity_ne_zero {C : ProperRefinement E B} {b : ℕ}
    {R : Fin b → BlockRefinement C.1}
    {test : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)}
    (hGeo : HasLeviDescentGeometricExpansion.{u, v, z} σ (μs B) C C test R) :
    leviDescentMultiplicity C R ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := hGeo.diagonal rfl
  have hpos : 0 < (Finset.univ.filter fun j => C.further (R j) = C).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  exact Nat.cast_ne_zero.mpr hpos.ne'

variable {CT : ∀ C : ProperRefinement E B,
  SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.1.Levi E)}
  (hCT : ∀ C, IsLeviInductionTransfer.{u, v, z} σ B (μs B) C.1 (μs C.1) (CT C))

omit [CharZero E] in
private theorem span_inducedTracesFrom_le (D : ProperRefinement E B) :
    Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B (μs B) D) ≤
      leviProperInducedSpan.{u, v, z} σ B (μs B) :=
  Submodule.span_le.mpr fun _ hd => Submodule.subset_span ⟨D.1, D.2.1, D.2.2, hd⟩

include hCT

private theorem geometric_sum_sub_multiplicity_mem_filtration
    (C D : ProperRefinement E B) (test : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E))
    {b : ℕ} {R : Fin b → BlockRefinement D.1}
    (hGeo : HasLeviDescentGeometricExpansion.{u, v, z} σ (μs B) C D test R)
    {X : Type z} [AddCommGroup X] [Module ℂ X]
    (Ξ : Representation ℂ (D.1.Levi E) X) (hΞ : IsAdmissible Ξ) (hΞirr : Ξ.IsIrreducible)
    (a : Ξ.Equiv (Ξ.comp (leviAut σ D.1).toMonoidHom)) (hI : IsAdmissible (Ind[B,D.1] Ξ)) :
    let U := leviProperInducedSpan.{u, v, z} σ B (μs B)
    let d := relativeInducedDistribution (B := B) σ (μs B) Ξ a hI
    d ∘ₗ test - leviDescentMultiplicity D R • d ∈
      (leviInducedFiltration.{u, v, z} σ B (μs B) (D.1.length + 1)).map U.subtype := by
  classical
  let U := leviProperInducedSpan.{u, v, z} σ B (μs B)
  let d := relativeInducedDistribution (B := B) σ (μs B) Ξ a hI
  let P := leviInducedFiltration.{u, v, z} σ B (μs B) (D.1.length + 1)
  change d ∘ₗ test - leviDescentMultiplicity D R • d ∈ P.map U.subtype
  have hΞlen : (SmoothRep.of Ξ hΞ.1).HasFiniteLength :=
    SmoothRep.hasFiniteLength_of_isIrreducible (A := SmoothRep.of Ξ hΞ.1) hΞirr
  obtain ⟨hF, hsum⟩ := hGeo.trace_sum X Ξ hΞ hΞlen a hI
  let S := fun i => D.further (R i)
  let J := fun i => relJacquet (D.further_le (R i)) Ξ
  let aJ := fun i => relJacquetSigmaIntertwiner σ (D.further_le (R i)) a
  let cell : Fin b → Dist := fun i => relativeInducedDistribution σ (μs B) (J i) (aJ i) (hF i)
  change d ∘ₗ test = ∑ i, cell i at hsum
  let keep : Fin b → Dist := fun i => if S i = D then d else 0
  have hkeep : ∑ i, keep i = leviDescentMultiplicity D R • d := by
    simp only [keep, S, ← Finset.sum_filter, Finset.sum_const, leviDescentMultiplicity,
      Nat.cast_smul_eq_nsmul]
  have hcell (i : Fin b) : cell i - keep i ∈ P.map U.subtype := by
    by_cases he : S i = D
    · have heq : cell i = d := relativeInducedDistribution_jacquet_self σ (μs B)
        (congrArg Subtype.val he) (D.further_le (R i)) Ξ a hI (hF i)
      rw [heq, show keep i = d by simp [keep, he], sub_self]
      exact Submodule.zero_mem _
    · rw [show keep i = 0 by simp [keep, he], sub_zero]
      have hlt : D.1.length + 1 ≤ (S i).1.length :=
        (D.further_eq_or_length_lt (R i)).resolve_left he
      obtain ⟨hJ, hJlen⟩ := relJacquet_admissible_finiteLength_of_charZero
        (D.further_le (R i)) Ξ hΞ hΞlen
      have hm : cell i ∈ Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B (μs B) (S i)) :=
        relInduced_twistedDistribution_mem_span.{u, v, z, z} σ (μs B) (S i) (μs (S i).1)
          (hCT (S i)) (J i) hJ hJlen (aJ i) (hF i)
      let x : U := ⟨cell i, span_inducedTracesFrom_le σ μs (S i) hm⟩
      have hp : leviInducedPiece.{u, v, z} σ B (μs B) (S i) ≤ P :=
        le_iSup_of_le (S i) (le_iSup_of_le hlt le_rfl)
      exact ⟨x, hp hm, rfl⟩
  rw [hsum, ← hkeep, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => hcell i

/-- On a source piece, descent acts by its whole-source multiplicity modulo the
traces induced from shapes with more blocks. -/
theorem leviDescent_sub_multiplicity_mem_filtration
    (C D : ProperRefinement E B) (test : SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E))
    {b : ℕ} {R : Fin b → BlockRefinement D.1}
    (hGeo : HasLeviDescentGeometricExpansion.{u, v, z} σ (μs B) C D test R) :
    let U := leviProperInducedSpan.{u, v, z} σ B (μs B)
    ∀ (T : Module.End ℂ U), (∀ y : U, (T y : Dist) = (y : Dist) ∘ₗ test) →
    ∀ x : U, x ∈ leviInducedPiece.{u, v, z} σ B (μs B) D →
    T x - leviDescentMultiplicity D R • x ∈
      leviInducedFiltration.{u, v, z} σ B (μs B) (D.1.length + 1) := by
  intro U T hT x hx
  let P := leviInducedFiltration.{u, v, z} σ B (μs B) (D.1.length + 1)
  let precomp : Dist →ₗ[ℂ] Dist := LinearMap.lcomp ℂ ℂ test
  let difference := precomp - leviDescentMultiplicity D R • (LinearMap.id : Dist →ₗ[ℂ] Dist)
  have hspan : Submodule.span ℂ (leviInducedTracesFrom.{u, v, z} σ B (μs B) D) ≤
      (P.map U.subtype).comap difference := by
    apply Submodule.span_le.mpr
    rintro d ⟨X, iAdd, iMod, Ξ, hΞ, hΞirr, a, hI, hd⟩
    change d ∘ₗ test - leviDescentMultiplicity D R • d ∈ P.map U.subtype
    rw [hd]
    exact geometric_sum_sub_multiplicity_mem_filtration σ μs hCT C D test hGeo Ξ hΞ hΞirr a hI
  have hm : U.subtype (T x - leviDescentMultiplicity D R • x) ∈ P.map U.subtype := by
    change (T x : Dist) - leviDescentMultiplicity D R • (x : Dist) ∈ P.map U.subtype
    rw [hT]
    exact hspan hx
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hm
  exact U.subtype_injective he ▸ hy

end Langlands.BaseChange.TwistedLeviPaleyWiener
