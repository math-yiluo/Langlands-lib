import Langlands.Stabilization.Local.TwistedStableChart
import Langlands.Stabilization.Local.TwistedStableHeightProof
import Langlands.Stabilization.Local.TwistedSubtractionProof
import Langlands.Stabilization.Local.CompactClassProof
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Projected cutoffs and finite reconstruction of stable classes -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
  {N : Type} {B : CentralTower Y N}

private theorem quotient_equiv (A D : Tests.{0,0}) (P : A.Test →ₗ[ℂ] D.Test)
    (hs : Function.Surjective P)
    (he : ∀ f g, A.classOf f = A.classOf g ↔ D.classOf (P f) = D.classOf (P g)) :
    ∃ e : A.Q ≃ₗ[ℂ] D.Q, ∀ f, e (A.classOf f) = D.classOf (P f) := by
  have hk : A.kernel ≤ LinearMap.ker (D.classOf.comp P) := by
    intro f hf
    rw [← A.ker_classOf, LinearMap.mem_ker] at hf
    have := (he f 0).mp (by rw [hf, map_zero])
    rw [map_zero, map_zero] at this
    exact this
  let t := A.kernel.liftQ (D.classOf.comp P) hk
  have hb : Function.Bijective t := by
    constructor
    · intro x y h
      obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective x
      obtain ⟨g, rfl⟩ := A.kernel.mkQ_surjective y
      exact (he f g).mpr h
    · intro x
      obtain ⟨g, rfl⟩ := D.kernel.mkQ_surjective x
      obtain ⟨f, rfl⟩ := hs g
      exact ⟨A.classOf f, rfl⟩
  exact ⟨LinearEquiv.ofBijective t hb, fun _ => rfl⟩

omit [CharZero F] in
private theorem average_cut (P : BottomAverage B) (f : SchwartzBruhat (rationalPoints Y.J))
    (b : HeightImage Y.θ → ℂ) (x : rationalPoints Y.J) :
    (P.proj ((lowerHeight Y).compactCut b f)).val x =
      b ((twistedHeight Y.θ).height (Y.E.project x)) * (P.proj f).val x := by
  rw [P.formula, P.formula, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hc : Y.E.project (B.center z) = 1 := by
    rw [← MonoidHom.mem_ker, Y.E.project_ker]
    exact ⟨B.e z, rfl⟩
  change b ((twistedHeight Y.θ).height (Y.E.project (B.center z * x))) * f (B.center z * x) *
    (B.χ z : ℂ) = _
  rw [map_mul, hc, one_mul, mul_assoc]

set_option maxHeartbeats 1500000 in
theorem twistedStableChart : TwistedStableChartStatement.{w} := by
  intro F _ _ _ _ _ Y N B P
  have h := twistedStableHeight Y
  constructor
  · have atH (p : Regular Y.φ) (b : HeightImage Y.θ → ℂ) (f : SchwartzBruhat (rationalPoints Y.J)) :
        Y.tests.orbital p (P.proj ((lowerHeight Y).compactCut b f)) =
          b (stableHeight Y p) * Y.tests.orbital p (P.proj f) := by
      have hz := (h.2.1 p).2
        (P.proj ((lowerHeight Y).compactCut b f) - b (stableHeight Y p) • P.proj f)
      have he : Y.tests.orbital p
          (P.proj ((lowerHeight Y).compactCut b f) - b (stableHeight Y p) • P.proj f) = 0 := by
        apply hz
        intro x hx
        change (P.proj ((lowerHeight Y).compactCut b f)).val x -
          b (stableHeight Y p) * (P.proj f).val x = 0
        change (twistedHeight Y.θ).height (Y.E.project x) = stableHeight Y p at hx
        rw [average_cut, hx, sub_self]
      erw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at he
      exact he
    let O : LowerChart Y :=
      { haar := Y.tests.haar
        ht := stableHeight Y
        value := fun p => (Y.tests.orbital p).comp P.proj
        atHeight := atH }
    refine ⟨O, ⟨rfl, rfl, fun _ _ => rfl⟩, ?_⟩
    apply quotient_equiv O.compact Y.tests P.proj P.onto
    intro f g
    erw [O.compact.classOf_eq_iff, Y.tests.classOf_eq_iff]
    exact Iff.rfl
  · intro O ho T R i f x hx
    obtain ⟨R', hu, _, _, hs⟩ := twistedSubtraction T
    have eq := hu R
    subst R'
    obtain ⟨Ω, hΩ, hz⟩ := (hs i).1 f
    obtain ⟨E, he⟩ := h.2.2 Ω hΩ
    refine ⟨E, (OrbitalChart.compactClass O).1 x E ?_⟩
    intro p hp
    rw [ho.2.1] at hp
    obtain ⟨hm, hd⟩ := h.2.1 p
    exact (hx p hm).trans (hz _ _ hd (he p hp))

end Langlands.Stabilization.Local.Twisted
