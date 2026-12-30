import Langlands.Stabilization.Local.WeightedPadic.SpectrumComparison
import Langlands.Stabilization.Local.WeightedPadic.RationalPhiProof
import Langlands.Stabilization.Local.Schwartz.CoefficientProof
import Langlands.Stabilization.Local.AlmostCompactProof
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Comparing compact weighted characters on all presentations and their image -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis HeightChart
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

/-- A slice in the original chart is fixed by cutting at the corresponding lattice point. -/
private theorem cut_same_slice {G B : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [AddCommGroup B] {Λ : Type} [AddCommGroup Λ] (D : HeightChart G B) (e : B ≃+ Λ)
    (y : B) (φ : D.ac) :
    (heightCoordinates D e 0).compactCut (point (e y)) (D.slice y φ) = D.slice y φ := by
  apply Subtype.ext
  funext g
  have he : (heightCoordinates D e 0).height g = e (D.height g) := by
    simp [heightCoordinates, height]
  rw [compactCut_apply, he, slice_apply]
  by_cases h : D.height g = y <;> simp [HeightChart.point, h]

/-- Compute a Fourier coefficient directly on a compact representative. -/
private theorem traceAt_coefficient (S : Weighted.SpectralFrame M)
    (hS : FullLattice (Weighted.heightLattice S.n)) (τ : TemperedOmega.{u} M)
    (x : Weighted.heightLattice S.n) (φ : SchwartzBruhat (rationalPoints M.G)) :
    heightCoefficient S.σ (fun s => τ.traceAt S.e s φ) x =
      τ.trace ((heightCoordinates (Weighted.twistedHeight M.α) S.e 0).compactCut (point x) φ) := by
  let D := heightCoordinates (Weighted.twistedHeight M.α) S.e 0
  have hc := (heightCutoff S.σ hS D.linear D.loc D.origin M.D.dg τ.π.representation
    τ.admissible τ.A.toLinearMap φ).1 x
  exact hc.trans (congrArg τ.trace (Schwartz.slice_includeTest D φ x).symm)

/-- The rational compact map is characterized by the small Levi spectrum. -/
theorem spectrumComparison : SpectrumComparisonStatement.{u} := by
  intro F _ _ _ _ _ X M L S A pull J T V _ _ P hS hA hp hin heq Q
  obtain ⟨hw, hex, laws⟩ :=
    rationalPhiStatement.{u,0,0,0,0,0} L S.e A.e pull S.σ J P hS hA hp hin heq
  obtain ⟨ht, hj, hreg, hfin, hpw, hdesc⟩ := hin
  let D := Weighted.twistedHeight M.α
  let D' := heightCoordinates D S.e 0
  let O := Weighted.sourceChart M
  have htc (τ : TemperedOmega.{u} M) (x : Weighted.heightLattice S.n)
      (φ : SchwartzBruhat (rationalPoints M.G)) :
      P.spectrum.traceCoefficient S.σ τ x (O.compact.classOf φ) =
        τ.trace (D'.compactCut (point x) φ) := by
    change P.spectrum.traceCoefficient S.σ τ x ((latticeOrbits M S.e).compact.classOf φ) = _
    simp only [WeightedSpectrum.traceCoefficient, ht]
    exact traceAt_coefficient S hS τ x φ
  have hwc (τ : TemperedOmega.{u} M) (y : Weighted.HeightImage M.α) (f : X.tests.Test) :
      P.spectrum.weightedCoefficient S.σ τ (S.e y) f = rationalCoefficient S.e S.σ J τ y f := by
    simp only [WeightedSpectrum.weightedCoefficient, hj, rationalCoefficient]
  refine ⟨⟨hreg, hfin, hpw, hdesc, ?_, ?_⟩, hex, ?_⟩
  · rintro ⟨_, τ, rfl⟩ x b φ
    change P.spectrum.traceCoefficient S.σ τ x (O.compact.classOf (D'.compactCut b φ)) =
      b x * P.spectrum.traceCoefficient S.σ τ x (O.compact.classOf φ)
    have hc : D'.compactCut (point x) (D'.compactCut b φ) = b x • D'.compactCut (point x) φ :=
      Subtype.ext (D'.cut_point φ.val b x)
    erw [htc, htc, hc, map_smul, smul_eq_mul]
  · rintro ⟨_, τ, rfl⟩ x b f
    obtain ⟨y, rfl⟩ := S.e.surjective x
    change P.spectrum.weightedCoefficient S.σ τ (S.e y) ((Weighted.twistedHeight X.α).compactCut b f) =
      b (Weighted.leviHeight L.L (S.e.symm (S.e y))) * P.spectrum.weightedCoefficient S.σ τ (S.e y) f
    erw [hwc, hwc, AddEquiv.symm_apply_apply, hw]
  intro h
  let Ψ := rationalPhiCompact L S.e S.σ J h
  -- The new index is the range of `P.rep`, so both directions use the same coefficients.
  have hmatches (f : X.tests.Test) (φ : D.ac) :
      Q.Matches f (O.almost.classOf φ) ↔
        ∀ (τ : TemperedOmega.{u} M) y, τ.trace (D.slice y φ) = rationalCoefficient S.e S.σ J τ y f := by
    have hs (τ : TemperedOmega.{u} M) (y : Weighted.HeightImage M.α) :
        (P.spectrum.traceCoefficient S.σ τ (S.e y) (O.compact.classOf (D.slice y φ)) =
          P.spectrum.weightedCoefficient S.σ τ (S.e y) f) ↔
        τ.trace (D.slice y φ) = rationalCoefficient S.e S.σ J τ y f := by
      rw [htc, hwc, cut_same_slice D S.e y φ]
    constructor
    · intro hm τ y
      exact (hs τ y).mp (hm ⟨P.rep τ, τ, rfl⟩ y)
    · rintro hm ⟨_, τ, rfl⟩ y
      exact (hs τ y).mpr (hm τ y)
  obtain ⟨hcompact, -, -, -, -, hlocal, -⟩ := laws h
  have unique (f : X.tests.Test) (q : O.almost.Q) : Q.Matches f q ↔ q = Ψ f := by
    obtain ⟨φ, rfl⟩ := O.almost.kernel.mkQ_surjective q
    change Q.Matches f (O.almost.classOf φ) ↔ O.almost.classOf φ = Ψ f
    rw [hmatches]
    refine ⟨fun hm => ?_, hcompact f φ⟩
    apply (orbitalQuotient O.almost).2
    intro p
    -- Localizing at the height of this orbit determines its evaluation.
    let y := O.ht p
    have hc (τ : TemperedOmega.{u} M) (z : Weighted.HeightImage M.α) :
        τ.trace (D.compactCut (point z) (D.slice y φ)) =
          rationalCoefficient S.e S.σ J τ z f * point y z := by
      have hc' : D.compactCut (point z) (D.slice y φ) = point y z • D.slice z φ :=
        Subtype.ext (D.cut_point φ.val (point y) z)
      rw [hc', map_smul, smul_eq_mul, hm, mul_comm]
    have he := hlocal f (point y) (D.slice y φ) hc p
    rw [show point y (O.ht p) = 1 by simp [y, HeightChart.point], one_mul] at he
    exact he
  refine ⟨unique, fun a => LinearMap.ext fun f => ?_⟩
  exact (unique f (a.choose f)).mp ((a.choose_spec f _).mpr rfl)

end Langlands.Stabilization.Local.WeightedPadic
