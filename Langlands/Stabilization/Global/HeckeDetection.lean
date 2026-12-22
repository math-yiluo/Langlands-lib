import Langlands.Stabilization.Global.HeckeCompactSquares
import Langlands.Stabilization.Global.HeckeEigenvector
import Langlands.Stabilization.Global.HeckeSpectralWindow
import Langlands.TraceFormula.TwistedDiscrete.TranslateProfileEstimate
import Langlands.TraceFormula.CanonicalTwistedIsotypicTrace
import Langlands.Analysis.OperatorTraceProof

/-! # Spectral detection at the level and compact types of a Hecke test -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global.HeckeDiscrete

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)

local notation "H" => AdelicGroupPoints F X.G
local notation "V" => Lp ℂ 2 (canonicalMeasure F X.G)
local notation "ρ" => canonicalL2RightAction F X.G centralSplitTorusCharacter D.reductive
local notation "hρ" => norm_canonicalL2RightAction D.reductive
local notation "Πinf" => archimedeanAction ρ hρ (ContinuousMonoidHom.toMonoidHom (ofInfinite F X.G))

private theorem exists_output (p : D.Parts) (f : X.D.space) (h : D.character p f ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ w ∈ SelectedTrace.translateSpace ρ (D.copyOf p).space f.val := by
  let A := canonicalIntegratedAction F X.G D.reductive f.val (D.test f)
  have hne : ∃ x : (D.copyOf p).space, A x.val ≠ 0 := by
    by_contra! hz
    apply h
    have hzero : D.copyOp p f = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      change (D.copyOf p).space.orthogonalProjectionOnto (A x.val) = 0
      rw [hz x]
      exact map_zero _
    rw [character, hzero, operatorTrace_zero]
  obtain ⟨x, hx⟩ := hne
  refine ⟨A x.val, hx, ?_, ?_⟩
  · exact canonicalIntegratedAction_mem_of_invariant F X.G D.reductive
      (D.copyOf p).irreducible.1 (D.copyOf p).irreducible.2.2.1 f.val (D.test f) x.property
  · exact SelectedTrace.action_relations ρ hρ Measure.haar (CanonicalSelectedTrace.orbit D.reductive)
      f.val (D.test f) x.val

private theorem output_bound (b : X.D.Bound) (f : X.D.space) (hf : X.D.HasBound b f.val)
    (p : D.Parts) (w : V) (hw : w ∈ SelectedTrace.translateSpace ρ (D.copyOf p).space f.val) :
    w ∈ fixedIn ρ (D.copyOf p).space (finiteLevel b.level : Set H) ∧
    ∀ y : V, (fun k : X.D.K => ⟪Πinf (k.val)⁻¹ y, w⟫_ℂ) ∈ b.coeff := by
  refine ⟨⟨hw.1, ?_⟩, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    apply SelectedTrace.translateSpace_fixed hw
    intro x
    change f.val ((ofFinite F X.G g)⁻¹ * x) = f.val x
    rw [← map_inv]
    exact hf.2.2.1 _ (b.level.inv_mem hg) x
  · intro y
    have := b.finite
    have hp := SelectedTrace.translateSpace_profile hw
      (fun k : X.D.K => ofInfinite F X.G k.val) b.coeff hf.1 (innerSL ℂ y)
    convert hp using 1
    funext k
    change ⟪ρ (ofInfinite F X.G (k.val)⁻¹) y, w⟫_ℂ =
      ⟪y, ρ (ofInfinite F X.G k.val) w⟫_ℂ
    rw [← inner_map_map_of_norm hρ (ofInfinite F X.G k.val) (ρ _ _),
      ← Module.End.mul_apply, ← map_mul, map_inv, mul_inv_cancel, map_one, Module.End.one_apply]

variable {d n : ℕ} {hs : SmoothOfRelativeDimension d X.G.X.hom}
  (R : CountedDiscreteSpectrum hs
    (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive))
  {Y : Fin n → smoothModel F d} {J : Finset (Fin n)}

/-- The counted frame and the adapted frame induce the same operator on
smooth vectors. The two lists of tangent directions can have different lengths. -/
def SameEllipticOperator (Y : Fin n → smoothModel F d) : Prop :=
  ∀ y ∈ smoothDomain hs Πinf, ellipticVector hs R.X Πinf y = ellipticVector hs Y Πinf y

/-- A uniform lower bound on the real part of the action of the central
signed sum on the chosen copies of the indicated constituents. -/
def HasSignedBound (hs : SmoothOfRelativeDimension d X.G.X.hom) (Y : Fin n → smoothModel F d)
    (J : Finset (Fin n)) (A : Set D.Parts) : Prop :=
  ∃ C : ℝ, ∀ p ∈ A, ∃ a : ℂ, -C ≤ a.re ∧ SignedAction hs Y J Πinf (D.copyOf p).space a

private theorem eigenrow_of_detecting
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {hs' : SmoothOfRelativeDimension d G.X.hom} {T : Fin n → smoothModel F d}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : Representation ℂ (AdelicGroupPoints F G) E} (hr : ∀ g y, ‖r g y‖ = ‖y‖)
    {π : InfiniteAdelicGroupPoints F G →* (E →L[ℂ] E)}
    (hp : ∀ g x, π g x = r (ofInfinite F G g) x)
    {s : ℂ} {y : E} (hy : y ∈ smoothDomain hs' π)
    (hn : ‖y‖ = 1) (he : ellipticVector hs' T π y = s • y) :
    SmoothEigenrow hs' T r y s ∧ star s = s ∧ 1 ≤ s.re := by
  have hh : SmoothEigenrow hs' T r y (star s) := by
    have hr := ellipticValue_row T hr (LinearIsometry.id) (π := π) hp hy
    refine ⟨fun v => (hr v).1, fun v => ?_⟩
    have hrv : ellipticValue hs' T (twistedOrbit r 1 y v) =
        ⟪ellipticVector hs' T π y, v⟫_ℂ := (hr v).2
    rw [hrv, he, inner_smul_left]
    rfl
  have hne : y ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  have hstar : star s = s := (hh.real hr hne).symm.trans (star_star s)
  rw [hstar] at hh
  exact ⟨hh, hstar, hh.one_le_re hs' T hr hn⟩

/-- A uniform signed bound gives uniform spectral detection on every Hecke
bound, at the very compact open level of that bound. -/
theorem hasSpectralBound_of_signed (hY : AdaptedFrame hs X.D.K Y J)
    (hR : D.SameEllipticOperator R Y) {A : Set D.Parts}
    (ha : D.HasSignedBound hs Y J A) (b : X.D.Bound) :
    D.HasSpectralBound R A b := by
  have hU : IsCompact (b.level : Set (FiniteAdelicGroupPoints F X.G)) :=
    X.D.compact_finite.of_isClosed_subset b.level.isClosed b.le
  obtain ⟨C, hC⟩ := ha
  have := b.finite
  obtain ⟨L, hL, hbound⟩ := hY.exists_ellipticBound.{0} b.coeff C
  refine ⟨b.level, hU, L, hL, ?_⟩
  intro f hf p hp hne
  obtain ⟨w, hw, hout⟩ := D.exists_output p f hne
  obtain ⟨hfix, hcoeff⟩ := D.output_bound b f hf p w hout
  obtain ⟨a, ha, hact⟩ := hC p hp
  let Z := fixedIn ρ (D.copyOf p).space (finiteLevel b.level : Set H)
  have hc : IsClosed (Z : Set V) := isClosed_fixedIn ρ (inner_map_map_of_norm hρ)
    (D.copyOf p).irreducible.1 _
  have : CompleteSpace Z := hc.completeSpace_coe
  have hi (g : InfiniteAdelicGroupPoints F X.G) (x : V) (hx : x ∈ Z) : Πinf g x ∈ Z := by
    refine ⟨(D.copyOf p).irreducible.2.2.1 _ x hx.1, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    change ρ (ofFinite F X.G k) (ρ (ofInfinite F X.G g) x) = ρ (ofInfinite F X.G g) x
    rw [← Module.End.mul_apply, ← map_mul, ← (factors_commute F X.G g k).eq,
      map_mul, Module.End.mul_apply]
    exact congrArg (ρ (ofInfinite F X.G g)) (hx.2 _ ⟨k, hk, rfl⟩)
  have hact' : SignedAction hs Y J Πinf Z a := fun u hu => hact u hu.1
  obtain ⟨s, y, hy, hsm, he, hn, hpair⟩ := hY.exists_detectingEigenvector hρ D.reductive
    X.D.compact (fun v => (D.regular.continuous v).comp (ofInfinite F X.G).continuous)
    Z hi hact' w hfix hw
  have hq := compactSquares_eq_of_signed (J := J) Πinf y hsm a s he (hact' ⟨y, hsm⟩ hy)
  obtain ⟨hrow, hre, hpos⟩ := eigenrow_of_detecting hρ (π := Πinf)
    (fun _ _ => rfl) hsm hn ((hR y hsm).trans he)
  have hsub := (le_isotypicPart hρ (D.copyOf p).irreducible).trans (isotypicPart_le_discretePart hρ _)
  exact ⟨s, hbound Πinf w y a s hsm (hcoeff y) hpair hq ha hre hpos,
    ⟨y, hy.1⟩, hn, ((R.level b.level hU).mem s y).mpr ⟨⟨hsub hy.1, hy.2⟩, hrow⟩⟩

theorem exists_character_support_of_signed (hY : AdaptedFrame hs X.D.K Y J)
    (hR : D.SameEllipticOperator R Y) {A : Set D.Parts}
    (ha : D.HasSignedBound hs Y J A) (b : X.D.Bound) :
    ∃ t : Finset A, ∀ f : X.D.space, X.D.HasBound b f.val →
      ∀ p ∉ t, D.character p.val f = 0 :=
  D.exists_character_support R (D.hasSpectralBound_of_signed R hY hR ha b)

end Langlands.Stabilization.Global.HeckeDiscrete
