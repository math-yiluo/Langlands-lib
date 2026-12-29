import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallExpansion

/-! # Wall tests for trace axes of arbitrary orientation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors Wall WeylLift WeylLift.CompactLabel
open Langlands.LinearLieGroup _root_.MeasureTheory Filter Module RefinementComparison
open scoped _root_.Topology NNReal

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart} {α : Dual ℝ P.splitPart}
  {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {W : WeylLift (P.refinement A) (Q.refinement B)} {k : ℝ≥0}

private local instance (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

namespace RootSpectrum

/-- The coordinates used along this gallery are nonconstant affine functions of the parameter. -/
def AffineCrossings (E : RootSpectrum S) (i j : CompactLabel S) (p : ℂ → S.ComplexDual) : Prop :=
  ∀ γ ∈ (labeling S).crossings i j, ∃ a : ℂ, a ≠ 0 ∧ ∃ b : ℂ, ∀ z, p z (E.axis γ) = a * z + b

set_option maxHeartbeats 1100000 in
theorem WallTests.gallery_of_affine {E : RootSpectrum S} {M : RootBases S}
    {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} {p : ℂ → S.ComplexDual} {i j : CompactLabel S}
    (h : E.WallTests M k σ) (ht : E.TraceAxes) (hk : k ≠ 0) (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (hp : E.AffineCrossings i j p) : HasConePair M k σ p i j (E.galleryDensity i j p) := by
  apply HasConePair.gallery hk hu hi
  intro X Y γ ha hw he hγ
  let l := chamber X
  let n := chamber Y
  let w := l.lift.ratio n.lift
  obtain ⟨a, hne, b, hcoord⟩ := hp γ hγ
  have hg : (fun z => p z (E.axis γ)) = shift a b hne := funext hcoord
  obtain ⟨δ, hd, hl⟩ := E.traceAxis ht l n ha he
  obtain ⟨hμ, fμ⟩ := M.rootVolume_laws hk n.lift w
  obtain ⟨hη, fη⟩ := M.rootVolume_laws hk l.lift w.inverseLift
  have hadm := l.pair.zeroLevi.isAdmissible_of_isIrreducible_isUnitary _ (l.lift.act_irreducible hi)
    (l.lift.act_unitary hu)
  apply HasConePair.ofNatural
  refine (h X Y γ ha hw he).conePair hμ hη (ratio_compact l n) (l.lift.act_unitary hu) hadm hd hl
    (hg.symm ▸ shift_entire a b hne) (hg.symm ▸ (shift a b hne).bijective) ?_
  intro z
  change p z (l.lift.split (l.lift.split.symm (E.axis γ))) = p z (E.axis γ)
  rw [l.lift.split.apply_symm_apply]

end RootSpectrum

/-- Orient only the variable used to find an initial region of the integral. -/
theorem WeylLift.exists_positive_rescaling {p : ℂ → P.ComplexDual}
    (hd : P.IsTraceDual α H) (hn : w.inversions.Nonempty) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    (hp : ∀ z, p z H = z) : ∃ e : ℂ ≃ₜ ℂ, w.PositiveSlope (fun z => p (e z)) := by
  obtain ⟨β, hβ⟩ := hn
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hl _ hβ)
  have hc : c ≠ 0 := by
    intro h
    exact hβ.1.1.1 (by rw [h, zero_smul])
  have he : P.splitTraceForm H = α := LinearMap.ext hd
  have ht : P.IsTraceDual (c • α) (c • H) := by
    intro Y
    rw [← P.splitTraceForm_apply, map_smul, he]
  have hc' := Complex.ofReal_ne_zero.mpr hc
  refine ⟨(Homeomorph.mulLeft₀ (c : ℂ) hc').symm, PositiveSlope.wall hβ.1 ht ?_ ?_⟩
  · rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]
    exact hl
  · intro z
    rw [map_smul, hp, Complex.real_smul]
    exact (Homeomorph.mulLeft₀ (c : ℂ) hc').apply_symm_apply z

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {x : A.ComplexDual}
  {E : RootSpectrum (P.refinement A)} {M : RootBases (P.refinement A)} {D : WallSpectrum}

set_option maxHeartbeats 1300000 in
theorem RootSpectrum.MatchesPositions.refined (h : E.MatchesPositions w x H D) (hH : H ≠ 0)
    (hW : W.rep = w.rep) (hK : W.rep ∈ R.maximalCompact)
    (hinner : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸))
    (hk : k ≠ 0) (hu : τ.IsUnitary) (hi : τ.IsIrreducible)
    (ht : E.TraceAxes) (tests : E.WallTests M k (P.refinementCoefficient A τ)) :
    RefinedDensity W τ x (M.rootVolume k W W)
      (M.rootVolume k (unitLift (P.refinement A)) W.inverseLift) D H := by
  intro p hp
  let i : CompactLabel (P.refinement A) := ⟨_, unitLift _, R.maximalCompact.one_mem⟩
  let j : CompactLabel (P.refinement A) := ⟨_, W, hK⟩
  let q := fun z => P.parabolicRefinementParameter A x (p z)
  have hr : W = (unitLift (P.refinement A)).ratio W := by
    apply eq_of_rep
    change W.rep = W.rep * (1 : G)⁻¹
    rw [inv_one, mul_one]
  have hc : (labeling (P.refinement A)).crossings i j = w.refinedDirections A :=
    (refinedDirections_eq hW hinner hK).symm
  have hh := h.density hH
  obtain ⟨ps, hs, -⟩ := h
  have ha : E.AffineCrossings i j q := by
    intro γ hγ
    obtain ⟨a, ha, X, he, -⟩ := hs γ (hc ▸ hγ)
    refine ⟨a, Complex.ofReal_ne_zero.mpr ha, x X, fun z => ?_⟩
    dsimp only [q]
    rw [he, P.parabolicRefinementParameter_apply, map_smul, hp, Complex.real_smul, add_comm]
  refine ⟨E.galleryDensity i j q,
    (tests.gallery_of_affine ht hk (refinement_unitary hu) (refinement_irreducible hi) ha).natural hr, ?_⟩
  suffices he : E.galleryDensity i j q = E.relativeDensity w x H by rwa [he]
  rw [galleryDensity, relativeDensity, hc]
  apply Finset.prod_congr rfl
  intro γ hγ
  obtain ⟨a, -, X, he, -⟩ := hs γ hγ
  funext z
  have hline : P.wallLine H 0 z H = z := P.wallLine_rightInverse hH 0 z
  simp only [Function.comp_apply, q, he, P.parabolicRefinementParameter_apply, map_smul, hp, hline]

open private RefinementComparison.Calculation.sFinite_root from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRefinedTests

set_option maxHeartbeats 2400000 in
theorem PrincipalGraph.tests_of_positions (a : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ x))
    (hw : w.rep = 1) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (htu : τ.IsUnitary) (hti : τ.IsIrreducible)
    (hH : H ≠ 0) (hd : P.IsTraceDual α H) (hn : w.inversions.Nonempty)
    (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) (hk : k ≠ 0)
    (ht : E.TraceAxes) (tests : E.WallTests M k (P.refinementCoefficient A τ))
    (h : E.MatchesPositions w x H D) :
    HasLineTests w σ (M.outer.rootVolume k w w) (M.outer.rootVolume k (unitLift P) w.inverseLift) D H := by
  obtain ⟨B,W,hW,hinner,⟨C⟩⟩ := commonGraph hw a htu hti
  have hK : W.rep ∈ R.maximalCompact := (hW.trans hw).symm ▸ R.maximalCompact.one_mem
  let c := unitLift (P.refinement A)
  have hs : P.splitPart ≤ (P.refinement A).splitPart := by rw [P.refinement_splitPart]; exact le_sup_right
  obtain ⟨hμ, fμ⟩ := M.outer.rootVolume_laws hk w w
  obtain ⟨hη, fη⟩ := M.outer.rootVolume_laws hk (unitLift P) w.inverseLift
  obtain ⟨hξ, fξ⟩ := M.rootVolume_laws hk W W
  obtain ⟨hζ, fζ⟩ := M.rootVolume_laws hk c W.inverseLift
  let J := w.continuationOfIrreducible hi hu hμ w.hasOppositeRepresentatives
  let K := w.inverseLift.continuationOfIrreducible (w.act_isIrreducible hi)
    (fun g => hu (w.levi g)) hη w.inverseLift.hasOppositeRepresentatives
  obtain ⟨t, ht'⟩ := exists_commonLine J K hH
  obtain ⟨f, ⟨F⟩, hf⟩ := h.refined hH hW hK hinner hk htu hti ht tests (P.wallLine H t) ht'.eval
  have hW' : W.inverseLift.rep = w.inverseLift.rep := congrArg Inv.inv hW
  have hq := projection_preserving hW hinner M hs k w W hW
  have hq' := projection_preserving hW' (inverse_inner hinner) M hs k (unitLift P) c rfl
  obtain ⟨e, hp⟩ := exists_positive_rescaling hd hn hl ht'.eval
  have hr := hp.refinement hW hinner x
  have hadm := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu
  have := RefinementComparison.Calculation.sFinite_root M.outer k w w
  have := RefinementComparison.Calculation.sFinite_root M.outer k (unitLift P) w.inverseLift
  let L : GraphComparison.Calculation w W σ τ (M.outer.rootVolume k w w)
      (M.outer.rootVolume k (unitLift P) w.inverseLift) (M.rootVolume k W W)
      (M.rootVolume k c W.inverseLift) D H := by
    refine ⟨x, C, J, K, P.wallLine H t, ht', F.A, F.opposite, ?_, ?_, f, ?_, hf⟩
    · exact (projection hW).coneComparison hμ hξ hq J F.forward e hp hr
    · exact (projection hW').coneComparison hη hζ hq' K F.opposite_integral
        ((Homeomorph.neg ℂ).trans e) hp.reverse hr.reverse
    · rw [F.returning_opposite]
      exact F.density
  exact L.tests (hw.symm ▸ R.maximalCompact.one_mem) hu hadm htu

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
