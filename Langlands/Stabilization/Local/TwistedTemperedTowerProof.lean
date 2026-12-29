import Langlands.Stabilization.Local.TwistedTemperedTower
import Langlands.Stabilization.Local.HeightCutoffProof

/-! # Simultaneous images of tempered presentations in all upper models -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open Endoscopy.Weighted.OrbitalGerm (Dist)
open HarmonicAnalysis Spectral Weighted WeightedPadic
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L}
  {S : CompactSystem (fun g => (G g).tests)} {H : PointLaws D S}

private theorem trace_zero (B : SpectralFrame M) (τ : TemperedOmega.{0} M)
    (f : SchwartzBruhat (rationalPoints M.G)) : τ.traceAt B.e 0 f = τ.trace f := by
  let C := heightCoordinates (twistedHeight M.α) B.e 0
  have hphase (x : Weighted.heightLattice B.n) : phase x 0 = 1 := by
    change phase x (QuotientAddGroup.mk (0 : _ →ₗ[ℝ] ℝ)) = 1
    rw [phase_mk]
    simp
  have hh : heightMultiply C.linear C.loc C.origin (fun x => phase x 0) f = f := by
    apply Subtype.ext
    funext g
    change phase (C.origin + C.linear (Additive.ofMul g)) 0 * f g = f g
    rw [hphase, one_mul]
  exact (imaginaryTrace_eq_heightMultiply C.linear C.loc C.origin M.D.dg τ.π.representation
    τ.admissible τ.A.toLinearMap 0 f).trans (congrArg τ.trace hh)

variable [CharZero F]

private def toUnitary (laws : TemperedTraceStatement.{0,0}) (h : AdmissibleCharacter M)
    (τ : TemperedOmega.{0} M) : PadicTraceBound.Unitary.{0} M := by
  let b := τ.unitary.choose
  let _ : NormedAddCommGroup τ.π :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ τ.π _ _ _ b.toInnerProductCore
  let _ : InnerProductSpace ℂ τ.π := InnerProductSpace.ofCore b.toInnerProductCore.toCore
  have ha (v : τ.π) : ‖τ.A v‖ = ‖v‖ := by
    change Real.sqrt (b.inner (τ.A v) (τ.A v)).re = Real.sqrt (b.inner v v).re
    rw [show b.inner (τ.A v) (τ.A v) = b.inner v v from τ.unitary.choose_spec v v]
  refine ⟨τ.π, τ.π.representation, τ.admissible, ?_, ⟨τ.A, ha⟩, τ.intertwines, ?_⟩
  · intro g v
    change Real.sqrt (b.inner (τ.π.representation g v) (τ.π.representation g v)).re =
      Real.sqrt (b.inner v v).re
    rw [b.invariant]
  · intro f hf
    exact ((laws M h).1 f).mp (fun p =>
      (iInf_le (fun i => LinearMap.ker (M.tests.orbital i)) p : M.tests.kernel ≤ _) hf) τ

namespace TemperedTower
variable (B : TemperedTower H)

private abbrev model (l g : N) (h : l < g) :=
  smallSpectrum (B.inc l g h) (B.frame l) (B.P l g h)

omit [CharZero F] in
private theorem inputs (l g : N) (h : l < g) :
    CharacterInputs (B.model l g h) (B.frame g) := by
  obtain ⟨_, eq, reg, fin, pw, ds⟩ := B.input l g h
  refine ⟨reg, fin, pw, ds, ?_⟩
  intro d hc hd i
  obtain ⟨_, τ, rfl⟩ := i
  have he := B.central l g h d hc hd τ
  rw [← eq] at he
  exact he

private def unit (laws : TemperedTraceStatement.{0,0}) (l g : N) (h : l < g)
    (i : (B.model l g h).I) : PadicTraceBound.Unitary.{0} (G l) :=
  toUnitary laws (B.admissible l) i.property.choose

private theorem realizes (laws : TemperedTraceStatement.{0,0}) (l g : N) (h : l < g) :
    (B.model l g h).RealizesTraces (B.unit laws l g h) := by
  intro i s f
  let P := B.P l g h
  have hi : P.rep i.property.choose = i.val := i.property.choose_spec
  have ht := (B.input l g h).1 i.property.choose s f
  change P.tr (P.twist s (P.rep i.property.choose)) _ = _ at ht
  rw [hi] at ht
  exact ht

private def tuple (laws : TemperedTraceStatement.{0,0}) (l : N) (τ : TemperedOmega.{0} (G l)) :
    Dist (G l).tests × (∀ g h, B.V l g h) :=
  ((toUnitary laws (B.admissible l) τ).trace, fun g h => (B.P l g h).rep τ)

private def index (laws : TemperedTraceStatement.{0,0}) (l g : N) (h : l < g)
    (i : Set.range (B.tuple laws l)) : (B.model l g h).I :=
  ⟨i.val.2 g h, i.property.choose, congrArg (fun z => z.2 g h) i.property.choose_spec⟩

private theorem onto (laws : TemperedTraceStatement.{0,0}) (l g : N) (h : l < g) :
    Function.Surjective (B.index laws l g h) := by
  rintro ⟨_, τ, rfl⟩
  exact ⟨⟨B.tuple laws l τ, τ, rfl⟩, rfl⟩

private theorem agree (laws : TemperedTraceStatement.{0,0}) (l g : N) (h : l < g)
    (i : Set.range (B.tuple laws l)) :
    (B.unit laws l g h (B.index laws l g h i)).trace = i.val.1 := by
  obtain ⟨_, τ, rfl⟩ := i
  apply LinearMap.ext
  intro q
  obtain ⟨f, rfl⟩ := (G l).tests.kernel.mkQ_surjective q
  let j := B.index laws l g h ⟨B.tuple laws l τ, τ, rfl⟩
  let τ' := j.property.choose
  let P := B.P l g h
  have eq : P.rep τ' = P.rep τ := j.property.choose_spec
  have ht (ρ : TemperedOmega.{0} (G l)) :
      P.tr (P.twist 0 (P.rep ρ)) ((G l).tests.classOf f) = ρ.trace f :=
    ((B.input l g h).1 ρ 0 f).trans (trace_zero (B.frame l) ρ f)
  change τ'.trace f = τ.trace f
  rw [← ht, ← ht τ, eq]

/-- Index by the image of the compact trace and all upper model classes. -/
def tower (laws : TemperedTraceStatement.{0,0}) : CharacterTower H where
  inc := B.inc
  project := B.project
  frame := B.frame
  model := B.model
  inputs := B.inputs
  π := B.unit laws
  traces := B.realizes laws
  I l := Set.range (B.tuple laws l)
  index := B.index laws
  onto := B.onto laws
  trace _ i := i.val.1
  agree := B.agree laws

theorem covers (laws : TemperedTraceStatement.{0,0}) : B.Covers (B.tower laws) := by
  intro l
  refine ⟨fun τ => ⟨B.tuple laws l τ, τ, rfl⟩, ?_, fun _ _ => rfl, ?_⟩
  · rintro ⟨_, τ, rfl⟩
    exact ⟨τ, rfl⟩
  · intro τ g h y f
    unfold rationalCoefficient
    rw [← (B.input l g h).2.1]
    rfl

theorem weight (laws : TemperedTraceStatement.{0,0}) (l g : N) (h : l < g)
    (i : (B.tower laws).I l) :
    ∃ τ : TemperedOmega.{0} (G l),
      ((B.tower laws).model l g h).P.spectrum.weighted ((B.tower laws).index l g h i) =
        B.J l g h τ := by
  obtain ⟨_, τ, rfl⟩ := i
  refine ⟨τ, ?_⟩
  rw [← (B.input l g h).2.1]
  rfl

theorem realization (laws : TemperedTraceStatement.{0,0})
    (compare : SpectrumComparisonStatement.{0}) (support : SpectralSupportLaws) :
    let A := B.tower laws
    (∀ l, Set.range (A.trace l) = {χ : Dist (G l).tests |
      ∃ τ : TemperedOmega.{0} (G l), ∀ f, χ ((G l).tests.classOf f) = τ.trace f}) ∧
    ∀ l g h, let U := B.inc l g h
      let e := (B.frame l).e
      let σ := (B.frame l).σ
      let J := B.J l g h
      (∃! Φ, IsRationalPhi U e σ J Φ) ∧
      ∀ hΦ : ∃! Φ, IsRationalPhi U e σ J Φ, ∀ f q,
        (∀ i y, A.slice l i y q = A.coeff l g h i y f) ↔ q = rationalPhiCompact U e σ J hΦ f := by
  intro A
  constructor
  · intro l
    obtain ⟨j, onto, tr, _⟩ := B.covers laws l
    apply Set.ext
    intro χ
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨τ, rfl⟩ := onto i
      exact ⟨τ, tr τ⟩
    · rintro ⟨τ, hτ⟩
      refine ⟨j τ, LinearMap.ext fun q => ?_⟩
      obtain ⟨f, rfl⟩ := (G l).tests.kernel.mkQ_surjective q
      exact (tr τ f).trans (hτ f).symm
  intro l g h U e σ J
  obtain ⟨_, ⟨d, hc, hd⟩, hs, _⟩ :=
    support (G g) (G l) U (B.model l g h) (B.frame g)
  obtain ⟨_, unique, comp⟩ := compare U (B.frame l) (B.frame g) d J (B.P l g h)
    (B.full l) (B.full g) hd (B.input l g h) (B.central l g h d hc hd)
  refine ⟨unique, fun hΦ f q => ?_⟩
  refine Iff.trans ?_ ((comp hΦ).1 f q)
  refine Iff.trans ?_ (((hs (A.π l g h) (A.traces l g h)).2.2 f q).symm)
  constructor
  · intro he j y
    obtain ⟨i, rfl⟩ := A.onto l g h j
    rw [A.agree]
    exact he i y
  · intro he i y
    have hh := he (A.index l g h i) y
    rw [A.agree] at hh
    exact hh

end TemperedTower

theorem twistedTemperedTower : TwistedTemperedTowerStatement.{w} := by
  intro laws compare support F _ _ _ _ _ M N _ _ G L D S H B
  exact ⟨B.tower laws, B.covers laws, B.realization laws compare support⟩

end Langlands.Stabilization.Local.Twisted
