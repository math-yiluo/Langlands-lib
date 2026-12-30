import Langlands.Stabilization.Local.WeightedPadic.RationalApplicationReduction
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof
import Langlands.Stabilization.Local.SpectralMeasureProof
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The rational twisted weighted character map on the orbital quotient -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open HarishChandraSchwartz Schwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u r

namespace Rational

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {S : Weighted.SpectralFrame M}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {b : Submodule ℝ B} {C : RationalChambers L S.e R b}

private theorem standardFull (n : ℕ) : FullLattice (Weighted.heightLattice n) :=
  ⟨n, Pi.basisFun ℝ (Fin n), rfl⟩

private theorem frame (h : HasLatticeCoordinates M) : Nonempty (Weighted.SpectralFrame M) := by
  obtain ⟨full, ⟨e⟩⟩ := h.2.2
  obtain ⟨σ, hσ, -⟩ := (spectralMeasure _ full).2.2.1
  exact ⟨{
    n := Module.finrank ℤ (Weighted.HeightImage M.α)
    e := e
    σ := σ
    haar := hσ.1
    prob := hσ.2 }⟩

private theorem span_eq_top {V : Type} [AddCommGroup V] [Module ℂ V]
    [Subsingleton V] (s : Set V) : Submodule.span ℂ s = ⊤ := by
  apply top_unique
  intro x _
  rw [Subsingleton.elim x 0]
  exact Submodule.zero_mem _

private def emptyOrbits (S : Weighted.SpectralFrame M)
    [Subsingleton (traceSpan.{u} M S.e)] : TraceOrbits.{u} S.e where
  T := Empty
  orbit := Empty.elim
  source j := j.elim
  spans := span_eq_top _
  finite _ := ⟨∅, fun j => j.elim⟩
  image H := by
    refine ⟨H, fun a _ _ => ⟨0, isBiInvariant_zero _, ?_⟩⟩
    intro x
    exact (map_zero x.val).trans ((congrArg a (Subsingleton.elim x 0)).trans (map_zero a)).symm

private theorem zeroCharacter (L : SourceLevi X M) (S : Weighted.SpectralFrame M) :
    RationalChambers.CharacterLaws.{u,0,0} L S.e 0 := by
  refine ⟨fun _ _ => ⟨fun _ _ => contDiff_const (c := (0 : ℂ)),
    continuous_const⟩, ?_, ?_⟩
  · intro A _ _ Γ g pull _ _ τ s t y f
    exact (mul_zero _).symm
  · intro σ _ _ τ f
    have hc (y : Weighted.HeightImage M.α) (φ : SchwartzBruhat (rationalPoints X.G)) :
        rationalCoefficient S.e σ (0 : RationalFamily.{u} X M _) τ y φ = 0 := by
      simp [rationalCoefficient, heightCoefficient]
    refine ⟨fun l N => ⟨0, fun x => ?_⟩, fun s => ?_, fun s => ?_, fun y => ⟨?_, fun a => ?_⟩⟩
    · simp [hc]
    · simp only [hc, mul_zero]
      exact summable_zero
    · simp [series, hc]
    · simp
    · simp [hc]

/-- For the zero trace span the twist action and both transforms are zero.
The compact separation assertion still uses the orbital quotient. -/
private theorem zeroModel (X : SourceSpace F) (S : Weighted.SpectralFrame M)
    [Subsingleton (traceSpan.{u} M S.e)]
    (hq : Subsingleton (Weighted.sourceChart M).compact.Q)
    (ht : ∀ τ : TemperedOmega.{u} M, ∀ s, τ.traceAt S.e s = 0) :
    ∃ P : RationalModel X (emptyOrbits.{u} S),
      IsRationalModel (emptyOrbits.{u} S) 0 P ∧ SpectralInput S.e 0 P := by
  let P : RationalModel X (emptyOrbits.{u} S) := {
    rep := fun τ => traceVector S.e τ 0
    twist := fun _ => 0
    zero := fun _ => Subsingleton.elim _ _
    add := fun _ _ _ => Subsingleton.elim _ _
    span := span_eq_top _
    orbit := (emptyOrbits.{u} S).orbit
    commute := fun j => Empty.elim j
    noFixed := fun H => (withoutFixed.{u} S.e H : Set _)
    tr := 0
    J := 0 }
  refine ⟨P, ⟨fun _ => rfl, fun _ _ _ => Subsingleton.elim _ _, rfl, fun _ => rfl,
    ?_, fun _ _ => rfl⟩, ?_, rfl, ?_, ?_, ?_, fun j => Empty.elim j⟩
  · intro x f
    exact (congrArg (fun z : traceSpan.{u} M S.e => z.val f) (Subsingleton.elim x 0)).symm
  · intro τ s f
    exact (congrArg (fun t : Distribution (rationalPoints M.G) => t f) (ht τ s)).symm
  · exact ⟨fun _ _ => continuous_const, fun _ _ => continuous_const⟩
  · intro _
    obtain ⟨H, -⟩ := ((Weighted.twistedHeight M.α).includeTest 0).property.1
    exact ⟨H, ∅, fun _ _ => ⟨fun _ _ _ => rfl, fun j => Empty.elim j⟩⟩
  · refine ⟨fun q _ => hq.elim q 0, fun H => ⟨H, ?_⟩⟩
    intro a _ _ _
    refine ⟨0, isBiInvariant_zero _, fun x => ?_⟩
    exact ((congrArg a (Subsingleton.elim x 0)).trans (map_zero a)).symm

private theorem solution_unique {J : RationalFamily.{u} X M (Weighted.heightLattice S.n)}
    (hw : ∀ J', C.IsWeightedFamily J' → J' = J) {Φ : PhiMap X M}
    (hΦ : ∀ Φ', IsRationalPhi L S.e S.σ J Φ' → Φ' = Φ)
    (w : C.IsWeightedFamily J) (p : IsRationalPhi L S.e S.σ J Φ) :
    ∀ H : Solution.{u} S C, H = ⟨J, w, Φ, p⟩ := by
  rintro ⟨J', w', Φ', p'⟩
  obtain rfl := hw J' w'
  obtain rfl := hΦ Φ' p'
  rfl

variable [CharZero F]

/-- One application of the localization and comparison theorems for either
central character case. The same pullback is used for both. -/
private theorem fromModel
    (localize : RationalPhiStatement.{u,0,0,0,0,0})
    (compare : SpectrumComparisonStatement.{u})
    (A : Weighted.SpectralFrame X)
    {pull : RealTorus (Weighted.heightLattice A.n) →+ RealTorus (Weighted.heightLattice S.n)}
    (hdual : DualProjection (projectLinear L S.e A.e) pull)
    {J : RationalFamily.{u} X M (Weighted.heightLattice S.n)}
    (w : C.IsWeightedFamily J) (hw : ∀ J', C.IsWeightedFamily J' → J' = J)
    (hc : RationalChambers.CharacterLaws.{u,0,0} L S.e J)
    (O : TraceOrbits.{u} S.e) (P : RationalModel X O)
    (hg : ∀ j, Nonempty (DescentGeometry C (O.source j).Q (O.source j).d))
    (hm : IsRationalModel O J P) (hi : SpectralInput S.e J P) :
    ∃ H : Solution.{u} S C, H.Laws ∧ ∀ H' : Solution.{u} S C, H' = H := by
  have hs := standardFull S.n
  have ha := standardFull A.n
  have he := hc.2.1 A.e pull ha hdual
  obtain ⟨cut, uniq, laws⟩ := localize L S.e A.e pull S.σ J P hs ha hdual hi he
  obtain ⟨conditions, -, hmatch⟩ := compare L S A pull J P hs ha hdual hi he
  let Φ := rationalPhi L S.e S.σ J uniq
  have hΦ : IsRationalPhi L S.e S.σ J Φ := uniq.exists.choose_spec
  let H : Solution.{u} S C := ⟨J, w, Φ, hΦ⟩
  refine ⟨H, ?_, solution_unique hw (fun _ h => uniq.unique h hΦ) w hΦ⟩
  refine ⟨hc, ?_, hΦ, ?_, uniq, fun h => ⟨rfl, laws h⟩, O, P, hg, hm, hi,
    conditions, hmatch uniq⟩
  · intro τ y f
    let z := Weighted.leviHeight L.L y
    have hpoint : HeightChart.point z z = 1 := by simp [HeightChart.point]
    exact (cut τ y (HeightChart.point z) f).trans
      ((congrArg (fun a => a * rationalCoefficient S.e S.σ J τ y f) hpoint).trans (one_mul _))
  · intro Ψ
    refine ⟨(laws uniq).2.1 Ψ, ?_⟩
    rintro rfl
    exact (laws uniq).1

/-- In the nonadmissible case we can discard any proposed orbit collection.
The empty collection is compatible with the very same chamber data. -/
private theorem solve
    (vanish : CentralVanishingStatement.{u,0,r})
    (weighted : RationalWeightedCharacterStatement.{u,0,0,r})
    (model : RationalModelStatement.{u,0,r})
    (localize : RationalPhiStatement.{u,0,0,0,0,0})
    (compare : SpectrumComparisonStatement.{u})
    (hX : UnitaryCharacter X) (S : Weighted.SpectralFrame M) (A : Weighted.SpectralFrame X)
    {pull : RealTorus (Weighted.heightLattice A.n) →+ RealTorus (Weighted.heightLattice S.n)}
    (hdual : DualProjection (projectLinear L S.e A.e) pull)
    (C : RationalChambers L S.e R b) (hC : Compatible.{u} S C) :
    Nonempty (Solution.{u} S C) ∧ Subsingleton (Solution.{u} S C) ∧
      ∀ H : Solution.{u} S C, H.Laws ∧
        (¬ AdmissibleCharacter M → H.J = 0 ∧ H.weightedCharacterPhiAc = 0) := by
  have hs := standardFull S.n
  obtain ⟨-, ambient, central⟩ := vanish L hX
  have existsSolution : ∃ H : Solution.{u} S C, H.Laws ∧ ∀ H' : Solution.{u} S C, H' = H := by
    by_cases hM : AdmissibleCharacter M
    · obtain ⟨O, hg⟩ := hC
      obtain ⟨-, ⟨J, w, hw⟩, laws⟩ := weighted C hs (ambient hM)
      obtain ⟨⟨P, hm, -⟩, hi⟩ := model C O hs (ambient hM) hM hg J w
      exact fromModel localize compare A hdual w hw (laws J w) O P hg hm (hi P hm)
    · obtain ⟨hq, -, -, hv⟩ := central hM
      obtain ⟨hspan, ht, -, family⟩ := hv S.e hs
      let : Subsingleton (traceSpan.{u} M S.e) := hspan
      obtain ⟨P, hm, hi⟩ := zeroModel.{u} X S hq ht
      exact fromModel localize compare A hdual (((family C).2 0).mpr rfl)
        (fun J => ((family C).2 J).mp) (zeroCharacter.{u} L S) (emptyOrbits.{u} S) P
        (fun j => Empty.elim j) hm hi
  obtain ⟨H, hH, unique⟩ := existsSolution
  refine ⟨⟨H⟩, ⟨fun U V => (unique U).trans (unique V).symm⟩, fun U => ⟨?_, ?_⟩⟩
  · rw [unique U]
    exact hH
  · intro hM
    obtain ⟨-, hq, -, hv⟩ := central hM
    have family := ((hv S.e hs).2.2.2 C).2
    exact ⟨(family U.J).mp U.weighted, LinearMap.ext fun _ => hq.elim _ _⟩

private theorem compatibleEuclidean
    (vanish : CentralVanishingStatement.{u,0,0})
    (chambers : RationalChambersStatement.{0,0})
    (geometry : DescentGeometryStatement.{u,0,0})
    (L : SourceLevi X M) (hX : UnitaryCharacter X) (S : Weighted.SpectralFrame M) :
    ∃ (n : ℕ) (R : Finset (EuclideanSpace ℝ (Fin n))) (b : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (C : RationalChambers L S.e R b), Compatible.{u} S C := by
  have hs := standardFull S.n
  by_cases hM : AdmissibleCharacter M
  · obtain ⟨n, R, b, C, O, hg⟩ := (geometry L S.e hs hX).2 hM
    exact ⟨n, R, b, C, O, hg⟩
  · obtain ⟨n, R, b, ⟨C⟩⟩ := (chambers L S.e hs).1
    have hv := (vanish L hX).2.2 hM
    let : Subsingleton (traceSpan.{u} M S.e) := (hv.2.2.2 S.e hs).1
    exact ⟨n, R, b, C, emptyOrbits.{u} S, fun j => Empty.elim j⟩

end Rational

open Rational

theorem rationalApplicationReduction : RationalApplicationReductionStatement.{u,r} := by
  intro chambers geometry vanish₀ weighted₀ model₀ vanish weighted model localize compare
    F _ _ _ _ _ X M L hX
  obtain ⟨hm, hx, project⟩ := rationalHeights.{0,0} L
  obtain ⟨A⟩ := frame hx
  refine ⟨hm, hx, frame hm, fun S => ⟨standardFull S.n, ?_⟩⟩
  obtain ⟨-, -, -, -, ⟨pull, hdual, -⟩, -⟩ :=
    project S.e A.e (standardFull S.n) (standardFull A.n)
  constructor
  · obtain ⟨n, R, b, C, hC⟩ := compatibleEuclidean vanish₀ chambers geometry L hX S
    obtain ⟨⟨H⟩, -, laws⟩ := solve vanish₀ weighted₀ model₀ localize compare hX S A hdual C hC
    exact ⟨n, R, b, C, hC, H, (laws H).1⟩
  · intro B _ _ _ R b C hC
    exact solve vanish weighted model localize compare hX S A hdual C hC

end Langlands.Stabilization.Local.WeightedPadic
