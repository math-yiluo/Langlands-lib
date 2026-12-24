import Langlands.Endoscopy.GlobalPacket.Exhaustion.FiniteWindow
import Langlands.Endoscopy.GlobalPacket.Exhaustion.BoundedRankTrace
import Langlands.Stabilization.Global.HeckeCasimir

/-! # Uniform finite rank at fixed Hecke bound and spectral radius -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Analysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion.Selected

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
  {Q : Type*} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)

local notation "H" => AdelicGroupPoints F X.G
local notation "V" => Lp ℂ 2 (canonicalMeasure F X.G)
local notation "ρ" => canonicalL2RightAction F X.G centralSplitTorusCharacter D.reductive
local notation "hρ" => norm_canonicalL2RightAction D.reductive
local notation "Πinf" => archimedeanAction ρ hρ (ContinuousMonoidHom.toMonoidHom (ofInfinite F X.G))

/-- All level and compact type constraints imposed on an output vector. -/
abbrev profile (b : X.D.Bound) : Submodule ℂ V :=
  SelectedTrace.profileAtLevel ρ hρ X.D.K b.level b.coeff

private def occursAt (N : Σ τ : AdelicTwist F X.G, AdelicSpectralNorms τ) (p : D.Parts) : Prop :=
  ∃ ν : CanonicalInfinitesimalCharacter F X.G N.1.smooth, N.2.imaginarySize ν = t ∧
    ∃ (U W : Subgroup H) (u : H → ℂ),
      p ∈ canonicalSelectedParts F X.G D.reductive N.1.smooth ν U W u

private theorem occursAt_of_mem (common : D.CommonNorms) (p : D.Parts) (hp : p ∈ D.parts q t c) :
    occursAt D t D.atInfinity p := by
  obtain ⟨S, hS, a, ha⟩ := hp
  have he : (⟨(D.level S hS).twist, (D.level S hS).norms⟩ :
      Σ τ : AdelicTwist F X.G, AdelicSpectralNorms τ) = D.atInfinity :=
    common S hS X.V (Finset.Subset.refl _)
  rw [← he]
  exact ⟨a.val.val.1, a.property.1, CanonicalSelectedTrace.outside (G := X.G) X.U.K S,
    awayPoints F X.G S, ((D.level S hS).label a.val).c, ha⟩

variable {d n : ℕ} {hs : SmoothOfRelativeDimension d X.G.X.hom}
  {Y : Fin n → smoothModel F d} {J : Finset (Fin n)}

/-- Evaluate the central element in an arbitrary copy of the selected class. -/
private theorem signed_copy (hY : AdaptedFrame hs X.D.K Y J)
    {ν : CanonicalInfinitesimalCharacter F X.G hs} {U W : Subgroup H} {u : H → ℂ}
    (M : Submodule ℂ V) (irr : IsIrreducibleSubrepresentation ρ M)
    (hm : (⟨isotypicPart ρ hρ M,M,irr,rfl⟩ : D.Parts) ∈
      canonicalSelectedParts F X.G D.reductive hs ν U W u) :
    SignedAction hs Y J Πinf M (hY.signedValue ν) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F X.G hs
  let := smoothLieGroup F X.G hs
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F X.G) := LieGroup.of_le (n := ∞) (by simp)
  unfold canonicalSelectedParts at hm
  exact ((isotypicPart_mem_selectedParts_iff irr).mp hm).2.2.1 ⟨signedSquares hs Y J,hY.2.2⟩

private theorem row_of_vector {s : ℂ} {y : V} (hy : y ∈ smoothDomain hs Πinf)
    (hn : ‖y‖ = 1) (he : ellipticVector hs Y Πinf y = s • y) :
    SmoothEigenrow hs Y ρ y s ∧ star s = s ∧ 1 ≤ s.re := by
  have h : SmoothEigenrow hs Y ρ y (star s) := by
    have hr := ellipticValue_row Y hρ (LinearIsometry.id) (π := Πinf) (fun _ _ => rfl) hy
    refine ⟨fun v => (hr v).1, fun v => ?_⟩
    have hv : ellipticValue hs Y (twistedOrbit ρ 1 y v) =
        ⟪ellipticVector hs Y Πinf y, v⟫_ℂ := (hr v).2
    rw [hv,he,inner_smul_left]
    rfl
  have hne : y ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  have hs' : star s = s := (h.real hρ hne).symm.trans (star_star s)
  rw [hs'] at h
  exact ⟨h,hs',h.one_le_re hs Y hρ hn⟩

/-- On a fixed radius a single finite spectral window detects the compact
profiles in every irreducible copy at the indicated finite level. -/
theorem detects_profile (A : D.SpectralFrame) (b : X.D.Bound) :
    ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ Detects (D.parts q t c) (profile D b) U := by
  have hU : IsCompact (b.level : Set (FiniteAdelicGroupPoints F X.G)) :=
    X.D.compact_finite.of_isClosed_subset b.level.isClosed b.le
  have := b.finite
  obtain ⟨C,hC⟩ := D.atInfinity.2.signedValue_bound A.adapted A.casimir t
  obtain ⟨L,hL,hbound⟩ := A.adapted.exists_ellipticBound.{0} b.coeff C
  let P := A.spectrum.level b.level hU
  refine ⟨window P L,finite_window P L hL,?_⟩
  intro M irr hp w hw hprof hne
  obtain ⟨ν,ht,_,_,_,hm⟩ := occursAt_of_mem D q t c A.common _ hp
  have hact := signed_copy D A.adapted M irr hm
  obtain ⟨hfixed,hcoeff⟩ := (SelectedTrace.mem_profileAtLevel ρ hρ X.D.K b.level b.coeff w).mp hprof
  let Z := fixedIn ρ M (finiteLevel b.level : Set H)
  have hc : IsClosed (Z : Set V) := isClosed_fixedIn ρ (inner_map_map_of_norm hρ) irr.1 _
  have : CompleteSpace Z := hc.completeSpace_coe
  have hfix : w ∈ Z := by
    refine ⟨hw,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact hfixed k hk
  have hi (g : InfiniteAdelicGroupPoints F X.G) (x : V) (hx : x ∈ Z) : Πinf g x ∈ Z := by
    refine ⟨irr.2.2.1 _ x hx.1,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    change ρ (ofFinite F X.G k) (ρ (ofInfinite F X.G g) x) = ρ (ofInfinite F X.G g) x
    rw [← Module.End.mul_apply, ← map_mul, ← (factors_commute F X.G g k).eq,
      map_mul, Module.End.mul_apply]
    exact congrArg (ρ (ofInfinite F X.G g)) (hx.2 _ ⟨k,hk,rfl⟩)
  have hact' : SignedAction D.atInfinity.1.smooth A.Z A.J Πinf Z (A.adapted.signedValue ν) :=
    fun u hu => hact u hu.1
  obtain ⟨s,y,hy,hsm,he,hn,hpair⟩ := A.adapted.exists_detectingEigenvector hρ D.reductive
    X.D.compact (fun v => (D.regular.continuous v).comp (ofInfinite F X.G).continuous)
    Z hi hact' w hfix hne
  have coeff : (fun k : X.D.K => ⟪Πinf (k.val)⁻¹ y,w⟫_ℂ) ∈ b.coeff := by
    convert hcoeff (innerSL ℂ y) using 1
    funext k
    change ⟪ρ (ofInfinite F X.G (k.val)⁻¹) y,w⟫_ℂ = ⟪y,ρ (ofInfinite F X.G k.val) w⟫_ℂ
    rw [← inner_map_map_of_norm hρ (ofInfinite F X.G k.val) (ρ _ _),
      ← Module.End.mul_apply, ← map_mul, map_inv, mul_inv_cancel, map_one, Module.End.one_apply]
  have hR := D.sameEllipticOperator_of_projection A.spectrum A.Z
    (A.adapted.canonicalSpectrum_X X.D.compact A.mass)
  obtain ⟨hrow,hre,hpos⟩ := row_of_vector D hsm hn ((hR y hsm).trans he)
  have hsq := compactSquares_eq_of_signed (J := A.J) Πinf y hsm _ s he (hact' ⟨y,hsm⟩ hy)
  have hs := hbound Πinf w y _ s hsm coeff hpair hsq (hC ν ht) hre hpos
  have hsub := (le_isotypicPart hρ irr).trans (isotypicPart_le_discretePart hρ _)
  exact ⟨y,hy.1,block_le_window P L hs ((P.mem s y).mpr ⟨⟨hsub hy.1,hy.2⟩,hrow⟩),hpair⟩

/-- Uniform finite dimension for the full selected space with these profiles. -/
theorem finite_profile (A : D.SpectralFrame) (b : X.D.Bound) :
    FiniteDimensional ℂ ↥(SelectedTrace.space (D.parts q t c) ⊓ profile D b) := by
  obtain ⟨U,_,h⟩ := detects_profile D q t c A b
  apply h.finite
  intro M _ irr w hw
  exact SelectedTrace.starProjection_mem_profileAtLevel ρ hρ X.D.K b.level b.coeff M irr.2.2.1 w hw

/-- The image lives in the common finite type and level, even when the
unramified class was selected using larger sets of places. -/
theorem operator_mem_profile (b : X.D.Bound) (f : X.D.space) (hf : X.D.HasBound b f.val)
    (x : SelectedTrace.space (D.parts q t c)) : (D.operator q t c f x).val ∈ profile D b := by
  have hw : (D.operator q t c f x).val ∈
      SelectedTrace.translateSpace ρ (SelectedTrace.space (D.parts q t c)) f.val := by
    rw [HeckeDiscrete.operator,← CanonicalSelectedTrace.action_eq]
    exact SelectedTrace.compressed_mem ρ hρ Measure.haar (CanonicalSelectedTrace.orbit D.reductive)
      _ (SelectedTrace.invariant _) (LinearIsometryEquiv.refl ℂ _) f.val (D.test f) x
  rw [profile,SelectedTrace.mem_profileAtLevel]
  constructor
  · intro g hg
    apply SelectedTrace.translateSpace_fixed hw
    intro y
    rw [← map_inv]
    exact hf.2.2.1 _ (b.level.inv_mem hg) y
  · have := b.finite
    exact SelectedTrace.translateSpace_profile hw (fun k : X.D.K => ofInfinite F X.G k.val)
      b.coeff hf.1

/-- Convert a uniform Hecke bound and a scalar integral estimate into
the bound for the selected trace. -/
def RankBound.ofFrame (A : D.SpectralFrame) (b : X.D.Bound)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] (test : E →ₗ[ℂ] X.D.space)
    (hb : ∀ a, X.D.HasBound b (test a).val) (C : ℝ)
    (hv : ∀ a, (∫ g, ‖(test a).val g‖ ∂(Measure.haar : Measure H)) ≤ C * ‖a‖) :
    RankBound D q t c test := by
  let Z := SelectedTrace.space (D.parts q t c)
  let U := (profile D b).comap Z.subtype
  let i : U →ₗ[ℂ] ↥(Z ⊓ profile D b) := (Z.subtype.comp U.subtype).codRestrict _
    (fun x => ⟨x.val.property,x.property⟩)
  have := finite_profile D q t c A b
  have hU : FiniteDimensional ℂ U := FiniteDimensional.of_injective i
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : ↥(Z ⊓ profile D b) => y.val) h)))
  exact ⟨Module.finrank ℂ U,C,hv,fun a => ⟨U,hU,le_rfl,operator_mem_profile D q t c b _ (hb a)⟩⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion.Selected
