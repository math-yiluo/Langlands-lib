import Langlands.Endoscopy.Tempered.SplitHoweStatement
import Langlands.Endoscopy.Tempered.SplitShellProof
import Langlands.Endoscopy.Tempered.ConicCharacterProof
import Langlands.Endoscopy.Tempered.MixedChartProof
import Langlands.Endoscopy.Generic.NilpotentFiberProof
import Langlands.Endoscopy.Generic.ExponentialBoundsProof
import Mathlib.Analysis.Matrix.Normed

/-! # From shell descent to Fourier bounds for split classical groups -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe v

namespace Tempered

open scoped Matrix.Norms.Operator in
/-- The mixed estimate and conjugation on overlaps for an exponential
chart in a faithful matrix realization, including over an extension. -/
theorem matrixMixedChart {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharZero F] {E : Type} [NormedField E] [NormedAlgebra F E]
    [FiniteDimensional F E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix ι ι E)ˣ) (Y : Submodule F (Matrix ι ι E)) [MulAction G Y]
    (act : ∀ (g : G) (x : Y), (g • x).val = g.val.val * x.val * (g.val⁻¹).val)
    (e : OpenPartialHomeomorph Y G) (h₀ : 0 ∈ e.source)
    (he : ∀ x ∈ e.source, (e x).val.val = NormedSpace.exp x.val) :
    MixedChart F e ∧
      ∀ (g : G) x, x ∈ e.source → g • x ∈ e.source → e (g • x) = g * e x * g⁻¹ := by
  let ρ : G →* Matrix ι ι E := (Units.coeHom _).comp G.subtype
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  let : @CompleteSpace (Matrix ι ι E) Matrix.linftyOpNormedRing.toUniformSpace :=
    FiniteDimensional.complete F (Matrix ι ι E)
  have hc := (Generic.exponentialBounds Y.subtypeL ρ e
    Topology.IsEmbedding.subtypeVal hρ h₀ he).1
  refine ⟨mixedChart e hc, ?_⟩
  intro g x hx hg
  apply hρ
  change (e (g • x)).val.val = g.val.val * (e x).val.val * (g.val⁻¹).val
  rw [he _ hg, he _ hx, act]
  let A : Matrix ι ι E ≃ₐ[F] Matrix ι ι E :=
    MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct g.val)
  have h := map_exp_sub_one A x.val
  rw [map_sub, map_one, sub_left_inj] at h
  exact h.symm

/-- The characteristic polynomial supplies the invariant for conic
vanishing. The geometric input is descent on a shell for this action. -/
theorem matrixHowe {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]
    {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (Matrix ι ι E)ˣ)
    (Y : Submodule F (Matrix ι ι E)) [DistribMulAction G Y]
    [SMulCommClass G F Y] [ContinuousSMul G Y]
    (act : ∀ (g : G) (x : Y), (g • x).val = g.val.val * x.val * (g.val⁻¹).val)
    (e : OpenPartialHomeomorph Y G) (hm : MixedChart F e)
    (he : ∀ (g : G) x, x ∈ e.source → g • x ∈ e.source → e (g • x) = g * e x * g⁻¹)
    {β : LinearMap.BilinForm F Y} (hb : ∀ (g : G) x y, β (g • x) (g • y) = β x y)
    [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ψ : UnitaryAdditiveCharacter F) (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y) (t : ℕ → Fˣ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (hπ : IsAdmissible π) (Q : Distribution Y) (ht : Tendsto (fun k => (t k : F)) atTop (𝓝 0))
    (hir : π.IsIrreducible)
    (hQ : ∀ (φ : SchwartzBruhat Y) f, InChart e φ f →
      Character.distribution μ π hπ f = Q (pairingFourierSB ψ hs hn dY φ))
    (shell : ∀ (p : Fˣ) (R : ℕ → Distribution Y),
      let N := {x : Y | IsNilpotent x.val}
      Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) →
      LatticeInvariance G R → ConicVanishing p N R → LocalHoweBounds N R) :
    let R k := dilateDistribution (t k ^ 2) Q
    LatticeInvariance G R → LocalHoweBounds {x : Y | IsNilpotent x.val} R := by
  intro R hi
  let _ := LocalGalois.localNormedField F
  obtain ⟨a, ha, ha'⟩ := NormedField.exists_norm_lt_one F
  let p : Fˣ := Units.mk0 a (norm_pos_iff.mp ha)
  have hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha'
  obtain ⟨_, χ, hc, hχ, hN⟩ := Generic.nilpotentFiber F G Y act
  have ht' : Tendsto (fun k => ((t k ^ 2 : Fˣ) : F)) atTop (𝓝 0) := by
    simpa only [Units.val_pow_eq_pow_val, zero_pow (by decide : 2 ≠ 0)] using ht.pow 2
  apply shell p R hp hi
  rw [← hN]
  exact conicCharacter ψ hs hn dY μ π hπ χ p e (fun k => t k ^ 2)
    hc hχ hb hm he hp ht' hir Q hQ

end Tempered

namespace SplitBC
open Tempered

set_option maxHeartbeats 800000 in
theorem splitHowe : SplitHoweStatement.{v} := by
  intro F _ _ _ _ _ b n G Y
  let _ := adjointAction b n F
  let _ := continuousAdjointAction b n F
  intro e β h₀ he hβ
  let _ := LocalGalois.localNormedField F
  let _ := LocalGalois.localNormedField_complete F
  let _ := LocalGalois.localNormedField_ultrametric F
  obtain ⟨hm, heq⟩ := matrixMixedChart (points b n F) (lieSpace b n F)
    (fun _ _ => rfl) e h₀ he
  have hb : ∀ (g : G) x y, β (g • x) (g • y) = β x y := by
    obtain ⟨c, rfl⟩ := hβ
    intro g x y
    change (c : F) • Matrix.trace (g.val.val * x.val * (g.val⁻¹).val *
        (g.val.val * y.val * (g.val⁻¹).val)) = (c : F) • Matrix.trace (x.val * y.val)
    have h : g.val.val * x.val * (g.val⁻¹).val * (g.val.val * y.val * (g.val⁻¹).val) =
        g.val.val * (x.val * y.val) * (g.val⁻¹).val := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [h, Matrix.trace_mul_cycle, Units.inv_mul, one_mul]
  refine ⟨heq, hb, ?_⟩
  intro _ _ _ _ _ _ _ μ _ _ ψ hs hn dY t V _ _ π hπ Q ht hir hQ
  let _ : DistribMulAction G Y :=
    { adjointAction b n F with
      smul_add := adjoint_add
      smul_zero := fun g => by
        apply Subtype.ext
        exact (congrArg (· * (g.val⁻¹).val) (mul_zero g.val.val)).trans (zero_mul _) }
  let _ := adjoint_commutes (F := F) b n
  exact matrixHowe (points b n F) (lieSpace b n F) (fun _ _ => rfl)
    e hm heq hb μ ψ hs hn dY t π hπ Q ht hir hQ (splitShell b n)

end SplitBC
end Langlands.Endoscopy
