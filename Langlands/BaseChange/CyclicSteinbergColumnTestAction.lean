import Langlands.BaseChange.CyclicSteinbergColumnFixedRowTwist
import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.LinearAlgebra.FiniteRankTraceExact

/-!
# Column-parahoric test action and the row intertwiner

The actual integrated action of a column-parahoric bi-invariant test sends
the block reversal image into its fixed vectors. Applying the normalized
row twist there leaves the test operator unchanged.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries Langlands.Hecke
open Langlands.HarmonicAnalysis

universe u v

namespace Langlands.BaseChange.CyclicSteinbergColumnTestAction

section Trace

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

open Langlands.JacquetLanglands

/-- An endomorphism acting as the identity on the fixed vectors gives the
ordinary character on tests whose action has image in those vectors. -/
theorem twistedDistribution_eq_of_fixed (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    {K J : Subgroup G} (A : Module.End ℂ V) (hA : ∀ v ∈ fixedVectors ρ K, A v = v)
    (φ : SchwartzBruhat G) (hφ : φ ∈ TestFunction.biInvariant K J) :
    twistedDistribution μ ρ hρ A φ = Character.distribution μ ρ hρ φ := by
  let T := Character.finiteRankIntegratedAction μ ρ hρ φ
  have he : A.comp T.val = T.val := by
    apply LinearMap.ext
    intro x
    exact hA _ (integratedAction_mem_fixedVectors μ ρ hρ.1 hφ x)
  rw [twistedDistribution_apply, Character.distribution_apply]
  exact (FiniteRankEnd.trace_comp_of_hasNoetherianRange T.val T.property A).symm.trans
    (congrArg FiniteRankEnd.trace (Subtype.ext he))

end Trace

section PrincipalSeries

open CyclicPrincipalSeriesDetTwist CyclicSteinbergColumnFixedRowTwist
open CyclicSteinbergRectangularParameters

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m r d : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)
  {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q)
  [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  (μG : Measure (GeneralLinear (m + 1) F)) [μG.IsHaarMeasure]

local notation "G" => GeneralLinear (m + 1) F
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "Z" => Fin (m + 1) → ℂˣ

/-- The row twist acts as the identity after the test operator on the
actual block reversal image. -/
def HasColumnTwistTestEquality (h : m + 1 = r * d) (hr : 0 < r) (z : Z) (ζ : ℂˣ) : Prop :=
  let V := principalSeries hϖ m hq z
  let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
  let K := (rotationParahoric hπ (columnShape h hr)).toSubgroup
  ∃ (S : (principalSeries hϖ m hq (z ∘ ((rectangularReversal h)⁻¹ : W))).IntertwiningMap V)
    (A : (twist η V).IntertwiningMap V),
    IsRectangularColumnModel hπ hϖ hq h z ζ S A ∧
    ∀ φ : SchwartzBruhat G, φ ∈ TestFunction.biInvariant K K →
    ∀ x : PrincipalSeries hϖ m hq z, x ∈ S.range.toSubmodule →
    let y := integratedAction μG V (principalSeries_smooth hϖ m hq z) φ x
    A y = y

theorem HasColumnTwistTestEquality.of_fixed {h : m + 1 = r * d} {hr : 0 < r} {z : Z} {ζ : ℂˣ}
    (hfix : HasColumnFixedTwist hπ hϖ hq h hr z ζ) :
    HasColumnTwistTestEquality hπ hϖ hq μG h hr z ζ := by
  obtain ⟨S, A, hmodel, hSA⟩ := hfix
  refine ⟨S, A, hmodel, fun φ hφ x hx => ?_⟩
  apply hSA
  · change ∃ v, S v = x at hx
    obtain ⟨v, rfl⟩ := hx
    refine ⟨integratedAction μG _ (principalSeries_smooth hϖ m hq _) φ v, ?_⟩
    exact integratedAction_intertwiner μG (principalSeries_smooth hϖ m hq _)
      (principalSeries_smooth hϖ m hq z) S φ v
  · exact integratedAction_mem_fixedVectors μG _ (principalSeries_smooth hϖ m hq z) hφ x

end PrincipalSeries

end Langlands.BaseChange.CyclicSteinbergColumnTestAction

namespace Langlands.BaseChange

open CyclicSteinbergRectangularParameters CyclicSteinbergColumnFixedRowTwist
open CyclicSteinbergColumnTestAction

/-- For the rectangular parameters, column-parahoric bi-invariant tests
on the actual reversal image have the same integrated action after applying
the normalized row twist. -/
def CyclicSteinbergColumnTestActionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (m r d : ℕ) {π : 𝒪[F]} (hπ : Irreducible π)
    {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (_hord : FML.ord F (ϖ : F) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q)
    [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
    (μG : Measure (GeneralLinear (m + 1) F)) [μG.IsHaarMeasure]
    (μ : Measure F) [μ.IsAddHaarMeasure] (_hmass : μ.real (𝒪[F] : Set F) = 1)
    (h : m + 1 = r * d) (hr : 0 < r) (scale : ℝ) (hs : 0 < scale)
    (ζ : ℂˣ), IsPrimitiveRoot (ζ : ℂ) r →
    HasColumnTwistTestEquality hπ hϖ hq μG h hr
      (rectangularParameters h q scale (by exact_mod_cast residueCardinality_pos hq) hs ζ) ζ

theorem cyclicSteinbergColumnTestAction : CyclicSteinbergColumnTestActionStatement.{u} := by
  intro F _ _ _ _ _ _ m r d π hπ ϖ hϖ hord q hq _ _ μG _ μ _ hmass h hr scale hs ζ hζ
  exact HasColumnTwistTestEquality.of_fixed hπ hϖ hq μG
    (hasColumnFixedTwist hπ hϖ hq μG hord μ hmass h hr scale hs ζ hζ)

end Langlands.BaseChange
