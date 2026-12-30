import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPhaseWalls
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagStabilizer
import Langlands.Representation.RealReductive.UnitaryCoinvariantLimit

/-! # The two complete-flag comparisons from geometric charts and the full representation -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.LocalFactor.Archimedean Langlands.Shimura _root_.MeasureTheory
  SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel SmoothModel.Component
  ArchimedeanFactors
open scoped NNReal
open private tempered_minimal from Langlands.Representation.RealReductive.UnitaryCoinvariantLimit

universe u v b

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace SmoothModel

namespace PhaseCoordinate

variable {M N : Type v}

/-- Compatibility of the additive character alone with the real ground character. -/
def Over (a : ℝˣ) : PhaseCoordinate M → Prop
  | .real _ r _ _ => r = a
  | .complex _ r _ _ => r = realToComplex a

/-- The self-dual measure law in the coordinate field. -/
def SelfDual : PhaseCoordinate M → Prop
  | .real _ r c _ => (c : ℝ) ^ 2 = |(r : ℝ)|
  | .complex _ r c _ => (c : ℝ) = ‖(r : ℂ)‖

theorem selfDual_map (f : M → N) (g : PhaseCoordinate M) : (g.map f).SelfDual ↔ g.SelfDual := by
  cases g <;> rfl

/-- The scale of self-dual measure over the real ground field. -/
def groundScale (a : ℝˣ) : ℝ≥0 := NNReal.sqrt ‖(a : ℝ)‖₊

theorem groundScale_pos (a : ℝˣ) : 0 < groundScale a :=
  NNReal.sqrt_pos.mpr (nnnorm_pos.mpr a.ne_zero)

theorem groundScale_sq (a : ℝˣ) : (groundScale a : ℝ) ^ 2 = |(a : ℝ)| := by
  rw [← NNReal.coe_pow, groundScale, NNReal.sq_sqrt, coe_nnnorm, Real.norm_eq_abs]

theorem Weight.realTrace_iff [Group M] [TopologicalSpace M] {σ : HilbertRepresentation.{v,b} M}
    {g : PhaseCoordinate M} {L : WallSpectrum} (h : Weight σ g L) (hs : g.SelfDual) (a : ℝˣ) :
    L.RealTrace a (groundScale a) (groundScale_pos a) ↔ g.Over a := by
  cases h with
  | @real g r c hc d hd he =>
    constructor
    · intro h
      cases h
      rfl
    · intro h
      change r = a at h
      subst r
      have e : c = groundScale a := by
        apply NNReal.eq
        exact (sq_eq_sq₀ c.coe_nonneg (groundScale a).coe_nonneg).mp
          (Eq.trans hs (groundScale_sq a).symm)
      subst c
      exact .real d (by simp [hd])
  | @complex g r c hc d hd he =>
    constructor
    · intro h
      cases h
      rfl
    · intro h
      change r = realToComplex a at h
      subst r
      have e : c = groundScale a ^ 2 := by
        apply NNReal.eq
        change (c : ℝ) = ‖((a : ℝ) : ℂ)‖ at hs
        rw [hs, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_pow, groundScale_sq]
      subst c
      exact .complex d (by simp [hd])

end PhaseCoordinate

open PhaseCoordinate

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {cells : CompactLabel S → JacquetCell U} {W : PhaseWalls S cells χ} {D : RootSpectrum S}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}

theorem PhaseChart.selfDual {w : WeylLift S T} {i j : JacquetCell U}
    {g : PhaseCoordinate S.zeroLeviSubgroup} {H : S.splitPart} (h : PhaseChart R χ w i j g H) :
    g.SelfDual := by cases h <;> assumption

/-- Test the specified additive character on the crossed directions. -/
def PhaseWalls.Over (W : PhaseWalls S cells χ) (a : ℝˣ) (j : CompactLabel S) : Prop :=
  ∀ α ∈ (labeling S).crossings (baseLabel S) j, (W.coord α).Over a

theorem PhaseWalls.Realizes.realTrace_iff (h : W.Realizes σ D) (a : ℝˣ) (j : CompactLabel S) :
    D.RealTrace a (groundScale a) (groundScale_pos a) j ↔ W.Over a j := by
  apply forall_congr'
  intro α
  apply forall_congr'
  intro ha
  have hr := ((labeling S).chamber (baseLabel S)).subset (((labeling S).mem_crossings _ _).mp ha).1
  obtain ⟨l,n,hg⟩ := W.exists_chart hr
  exact (h.weight α hr).realTrace_iff ((selfDual_map _ _).mp hg.selfDual) a

end SmoothModel

namespace ClassicalForm.FlagPair

open PhaseCoordinate

variable {N : ℕ} {K : Type u} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (hl : Function.Injective lab) {π : HilbertRepresentation.{v,b} P.pair.leviSubgroup}
  (hi : π.IsIrreducible) (hu : π.IsUnitary)

/-- The split parameter of the full irreducible unitary representation. -/
def phaseParameter : P.pair.ComplexDual := (exists_splitAction π hu hi).choose

theorem phaseParameter_spec : SplitAction π (P.phaseParameter hi hu) ∧
    ∀ X, (P.phaseParameter hi hu X).re = 0 := (exists_splitAction π hu hi).choose_spec

theorem phaseParameter_unique {t : P.pair.ComplexDual} (ht : SplitAction π t) :
    t = P.phaseParameter hi hu :=
  ht.unique (P.phaseParameter_spec hi hu).1 hi.1

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {cells : CompactLabel P.pair → JacquetCell U} (W : PhaseWalls P.pair cells χ)

include hl hi hu in
theorem phaseSpectrum_unique : ∃! D, W.Realizes (onZero π) D := by
  have hi' := (P.phaseParameter_spec hi hu).1.irreducible hi
  have hu' : (onZero π).IsUnitary := fun m => hu ⟨m,m.property.1⟩
  exact W.exists_unique_spectrum hi.1 fun m => P.scalar hl hi' hu' ⟨m,m.property.1⟩

/-- The unique spectrum with the geometric axes and observed compact weights. -/
def phaseSpectrum : RootSpectrum P.pair := (P.phaseSpectrum_unique hl hi hu W).exists.choose

theorem phaseSpectrum_spec : W.Realizes (onZero π) (P.phaseSpectrum hl hi hu W) :=
  (P.phaseSpectrum_unique hl hi hu W).exists.choose_spec

private local instance : MeasurableSpace P.pair.zeroLevi.zeroGroup := borel _
private local instance : BorelSpace P.pair.zeroLevi.zeroGroup := ⟨rfl⟩

omit [MeasurableSpace G] [BorelSpace G] in
include hl hi hu in
private theorem phaseDatum : ∃ μ, InducingDatum π (P.phaseParameter hi hu) μ := by
  obtain ⟨hs,hr⟩ := P.phaseParameter_spec hi hu
  have hi' := hs.irreducible hi
  have hu' : (onZero π).IsUnitary := fun m => hu ⟨m,m.property.1⟩
  obtain ⟨μ,_,ht⟩ := (tempered_minimal (onZero π) (P.minimal_of_injective hl) hi' hu').2
  exact ⟨μ,hs,hr,hu',hi',ht⟩

variable (h : CuspidalJacquetExistence.{u,v,b}) {a : ℝˣ} {j : CompactLabel P.pair}

include h

theorem ordinary_phase (w : WeylLift P.pair P.pair) (hk : w.rep ∈ R.maximalCompact)
    (ha : W.Over a ⟨P.pair,w,hk⟩) (he : π.IsEquivalent (w.actFull π)) :
    ∃! A, (P.phaseSpectrum hl hi hu W).FlagComparison π cells χ (P.phaseParameter hi hu)
      a (groundScale a) (groundScale_pos a) ⟨P.pair,w,hk⟩ A := by
  obtain ⟨μ,d⟩ := P.phaseDatum hl hi hu
  have s := P.phaseSpectrum_spec hl hi hu W
  exact P.ordinary_comparison hl d (s.flagCharts hi.1) h w hk ((s.realTrace_iff a _).mpr ha) he

theorem twisted_phase (ha : W.Over a j) {τ : G ≃* G}
    {ι : AlgebraInvolution ℝ (Matrix (Fin N) (Fin N) K)}
    {θ : P.pair.splitPart ≃ₗ[ℝ] j.pair.splitPart} (hτ : ParabolicPair.InverseTwist τ ι θ)
    (he : π.IsEquivalent (j.lift.actTwisted hτ π)) :
    ∃! A, (P.phaseSpectrum hl hi hu W).FlagComparison π cells χ (P.phaseParameter hi hu)
      a (groundScale a) (groundScale_pos a) j A := by
  obtain ⟨μ,d⟩ := P.phaseDatum hl hi hu
  have s := P.phaseSpectrum_spec hl hi hu W
  exact P.twisted_comparison hl d (s.flagCharts hi.1) h ((s.realTrace_iff a _).mpr ha) hτ he

end ClassicalForm.FlagPair
end Langlands.Endoscopy.GenericIntertwining
