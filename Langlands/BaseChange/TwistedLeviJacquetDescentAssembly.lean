import Langlands.BaseChange.InductionDescentFiltration
import Langlands.BaseChange.TwistedLeviJacquetMackeyStatement
import Langlands.BaseChange.TwistedCharacter.Devissage
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # Assembly of the Jacquet descent identity on Levi products -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear HarmonicAnalysis MeasureTheory

universe u v z

section LinearTransfer

variable {F : Type u} [CommRing F] {E : Type v} [Field E] [Algebra F E]
  [TopologicalSpace E] [IsTopologicalRing E] {n : ℕ} (σ : E ≃ₐ[F] E)
  {B C : BlockShape n} (hCB : C.parabolic E ≤ B.parabolic E)
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] [T2Space (B.Levi E)]
  [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  [MeasurableSpace (C.Levi E)] [BorelSpace (C.Levi E)] [T2Space (C.Levi E)]
  [LocallyCompactSpace (C.Levi E)] [TotallyDisconnectedSpace (C.Levi E)]
  (μ : Measure (B.Levi E)) [μ.IsHaarMeasure] (ν : Measure (C.Levi E)) [ν.IsHaarMeasure]

/-- Choose simultaneous test lifts on a basis and extend the choice linearly. -/
theorem exists_linearLeviJacquetTransfer
    (hRealize : ∀ f, ∃ φ, RealizesLeviJacquetTrace.{u, v, z} σ hCB μ ν f φ) :
    ∃ L, IsLeviJacquetTransfer.{u, v, z} σ hCB μ ν L := by
  classical
  let b := Module.Free.chooseBasis ℂ (SchwartzBruhat (C.Levi E))
  choose φ hφ using fun i => hRealize (b i)
  let L := b.constr ℂ φ
  refine ⟨L, ?_⟩
  intro f W _ _ ρ hρ hlen A
  obtain ⟨φ₀, hφ₀⟩ := hRealize 0
  obtain ⟨hJ, hJlen, _⟩ := hφ₀ W ρ hρ hlen A
  refine ⟨hJ, hJlen, ?_⟩
  have htrace : twistedDistribution μ ρ hρ A.toLinearMap ∘ₗ L =
      twistedDistribution ν _ hJ (relJacquetSigmaIntertwiner σ hCB A).toLinearMap := by
    apply b.ext
    intro i
    change twistedDistribution μ ρ hρ A.toLinearMap (L (b i)) = _
    rw [b.constr_basis ℂ φ i]
    obtain ⟨_, _, h⟩ := hφ i W ρ hρ hlen A
    exact h
  exact LinearMap.congr_fun htrace f

/-- A linear Jacquet transfer identifies the two distributions on every admissible
finite-length pair and gives finite length on the relative Jacquet side. -/
theorem twistedDistribution_comp_eq_of_leviJacquetTransfer
    {L : SchwartzBruhat (C.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)}
    (hL : IsLeviJacquetTransfer.{u, v, z} σ hCB μ ν L)
    {W : Type z} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (B.Levi E) W)
    (hρ : IsAdmissible ρ) (hlen : (SmoothRep.of ρ hρ.1).HasFiniteLength)
    (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom)) :
    ∃ hJ : IsAdmissible (relJacquet hCB ρ), (SmoothRep.of (relJacquet hCB ρ) hJ.1).HasFiniteLength ∧
      twistedDistribution μ ρ hρ A.toLinearMap ∘ₗ L =
        twistedDistribution ν _ hJ (relJacquetSigmaIntertwiner σ hCB A).toLinearMap := by
  obtain ⟨hJ, hJlen, _⟩ := hL 0 W ρ hρ hlen A
  refine ⟨hJ, hJlen, LinearMap.ext fun f => ?_⟩
  obtain ⟨_, _, h⟩ := hL f W ρ hρ hlen A
  exact h

/-- Finite-length twisted trace dévissage puts the transpose of the Jacquet transfer
on each irreducible trace in the fine Levi spectrum span. -/
theorem comp_mem_twistedSpectrum_span_of_leviJacquetTransfer
    {L : SchwartzBruhat (C.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E)}
    (hL : IsLeviJacquetTransfer.{u, v, z} σ hCB μ ν L)
    {θ : Distribution (B.Levi E)} (hθ : θ ∈ twistedSpectrum.{z, v} μ (leviAut σ B)) :
    θ ∘ₗ L ∈ Submodule.span ℂ (twistedSpectrum.{z, v} ν (leviAut σ C)) := by
  rcases hθ with ⟨W, iAdd, iMod, ρ, hρ, A, hirr, rfl⟩
  have hlen := SmoothRep.hasFiniteLength_of_isIrreducible (A := SmoothRep.of ρ hρ.1) hirr
  obtain ⟨hJ, hJlen, heq⟩ := twistedDistribution_comp_eq_of_leviJacquetTransfer
    σ hCB μ ν hL ρ hρ hlen A
  rw [heq]
  exact twistedDistribution_mem_of_finiteLength.{v, z} ν (leviAut σ C) _
    (SmoothRep.of (relJacquet hCB ρ) hJ.1) hJ hJlen (relJacquetSigmaIntertwiner σ hCB A)
    (fun _ hD hDirr _ A' => Submodule.subset_span
      (twistedDistribution_mem_twistedSpectrum ν (leviAut σ C) hD hDirr A'))

end LinearTransfer

/-- Assemble the identity from relative trace realization and the Mackey relations.
The witnesses satisfy the actual Jacquet transfer equality for each refinement. -/
theorem twistedLeviJacquetDescentWithTransfer_of_prerequisites
    (hRealize : TwistedLeviJacquetTraceRealizationStatement.{u, v, z})
    (hMackey : TwistedLeviJacquetMackeyStatement.{u, v, z})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [Field E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ)
    (hE : IsCyclicAlgebra σ l) :
    haveI : Module.Finite F E := hE.1
    letI : ∀ C : BlockShape n, MeasurableSpace (C.Levi E) := fun _ => borel _
    haveI : ∀ C : BlockShape n, BorelSpace (C.Levi E) := fun _ => ⟨rfl⟩
    haveI : ∀ C : BlockShape n, T2Space (C.Levi E) := fun C => levi_t2Space_of_finite F E C
    haveI : ∀ C : BlockShape n, LocallyCompactSpace (C.Levi E) := fun C =>
      levi_locallyCompactSpace_of_finite F E C
    haveI : ∀ C : BlockShape n, TotallyDisconnectedSpace (C.Levi E) := fun C =>
      levi_totallyDisconnectedSpace_of_finite F E C
    ∀ (μs : ∀ C : BlockShape n, Measure (C.Levi E)) [∀ C, (μs C).IsHaarMeasure]
      (B : BlockShape n)
      (CT : ∀ C : ProperRefinement E B, SchwartzBruhat (B.Levi E) →ₗ[ℂ] SchwartzBruhat (C.1.Levi E)),
      (∀ C, IsLeviInductionTransfer.{u, v, z} σ B (μs B) C.1 (μs C.1) (CT C)) →
      ∃ (L : ∀ C : ProperRefinement E B,
          SchwartzBruhat (C.1.Levi E) →ₗ[ℂ] SchwartzBruhat (B.Levi E))
        (c : ProperRefinement E B →₀ ℂ),
        (∀ C : ProperRefinement E B,
          IsLeviJacquetTransfer.{u, v, z} σ (B := B) (C := C.1) C.2.1 (μs B) (μs C.1) (L C)) ∧
        (∀ C, ∀ θ ∈ twistedSpectrum.{z, v} (μs B) (leviAut σ B),
          θ ∘ₗ L C ∈ Submodule.span ℂ (twistedSpectrum.{z, v} (μs C.1) (leviAut σ C.1))) ∧
        ∀ x ∈ leviProperInducedSpan.{u, v, z} σ B (μs B),
          x = c.sum fun C a => a • (x ∘ₗ (L C ∘ₗ CT C)) := by
  classical
  have : Module.Finite F E := hE.1
  let : ∀ C : BlockShape n, MeasurableSpace (C.Levi E) := fun _ => borel _
  have : ∀ C : BlockShape n, BorelSpace (C.Levi E) := fun _ => ⟨rfl⟩
  have : ∀ C : BlockShape n, T2Space (C.Levi E) := levi_t2Space_of_finite F E
  have : ∀ C : BlockShape n, LocallyCompactSpace (C.Levi E) := levi_locallyCompactSpace_of_finite F E
  have : ∀ C : BlockShape n, TotallyDisconnectedSpace (C.Levi E) :=
    levi_totallyDisconnectedSpace_of_finite F E
  intro μs _ B CT hCT
  choose L hL using fun C : ProperRefinement E B =>
    exists_linearLeviJacquetTransfer σ C.2.1 (μs B) (μs C.1)
      (hRealize F E σ l n hE B C.1 C.2.1 (μs B) (μs C.1))
  obtain ⟨T, a, hT, hdiag, hscalar, hcomp⟩ := hMackey F E σ l n hE μs B CT L hCT hL
  let depth (C : ProperRefinement E B) := C.1.length
  let P := leviInducedPiece.{u, v, z} σ B (μs B)
  have hbound (C : ProperRefinement E B) : depth C < n + 1 := Nat.lt_succ_of_le C.1.length_le
  have hzero : InductionDescent.filtration P depth 0 = ⊤ :=
    leviInducedFiltration_zero.{u, v, z} σ B (μs B)
  obtain ⟨c, hc⟩ := InductionDescent.exists_identity_expansion P depth (n + 1) hbound hzero
    T a hdiag hscalar hcomp
  refine ⟨L, c, hL, ?_, ?_⟩
  · exact fun C _ hθ => comp_mem_twistedSpectrum_span_of_leviJacquetTransfer
      σ C.2.1 (μs B) (μs C.1) (hL C) hθ
  · intro x hx
    let U := leviProperInducedSpan.{u, v, z} σ B (μs B)
    have hval := congrArg (fun S : Module.End ℂ U => U.subtype (S ⟨x, hx⟩)) hc
    simpa only [Module.End.one_apply, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, Submodule.subtype_apply, hT] using hval

/-- Forget the transfer equality to obtain the stated Jacquet descent identity. -/
theorem twistedLeviJacquetDescent_of_prerequisites
    (hRealize : TwistedLeviJacquetTraceRealizationStatement.{u, v, z})
    (hMackey : TwistedLeviJacquetMackeyStatement.{u, v, z}) :
    TwistedLeviJacquetDescentStatement.{u, v, z} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ l n hE μs _ B CT hCT
  obtain ⟨L, c, _, hspan, hid⟩ :=
    twistedLeviJacquetDescentWithTransfer_of_prerequisites hRealize hMackey F E σ l n hE μs B CT hCT
  exact ⟨L, c, hspan, hid⟩

end Langlands.BaseChange.TwistedLeviPaleyWiener
