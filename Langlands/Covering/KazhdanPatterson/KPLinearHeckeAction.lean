import Langlands.Covering.KazhdanPatterson.KPLinearFixedSupport

/-! # Spherical tests on a cuspidal operator realization -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Global Global.FiniteAdelicGL Automorphic CompactSplitting CompletionPadic
open Langlands.Unramified Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {V : Finset (FinitePlace K)} (S : CuspidalOperatorRealization K r)

local notation "W" => {v // v ∉ V}
local notation "A" => PositiveRankCuspidalClass.ofFixedRank S.isoClass

private theorem exact_presentation (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (h : KPLinearSupport r V A) :
    ∃ Q : CuspidalSpectralPresentation.{0, 0} S, Q.exceptional = V ∧
      ∀ v, (Q.localComponent v).IsIrreducible ∧ (Q.localComponent v).IsAdmissible := by
  obtain ⟨B, hI, hA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence K r S
  obtain ⟨P, hP⟩ := S.exists_presentation_of_finiteSlice B hI hA
  exact P.exists_exact_level hP ((kpLinearSupport_iff_fixed S hS).mp h)

/-- A nonzero endomorphism with range fixed at every outside place forces support. -/
theorem kpLinearSupport_of_range (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    {T : Module.End ℂ S.realization.Space} (hT : T ≠ 0)
    (h : ∀ w : W, LinearMap.range T ≤ fixedVectors (S.realization.localRepresentation w.val)
      (sphericalSubgroup (padicField w.val) r)) :
    KPLinearSupport r V A := by
  apply kpLinearSupport_of_fixed hS
  intro v hv hbot
  rw [localIntegral_eq_sphericalSubgroup K v r] at hbot
  exact hT (LinearMap.range_eq_bot.mp (le_bot_iff.mp ((h ⟨v, hv⟩).trans hbot.le)))

attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

/-- The locally integrated spherical test, acting on the full realization space. -/
def kpLinearHeckeAction (v : FinitePlace K) (f : SphericalHeckeAlgebra (padicField v) r) :
    Module.End ℂ S.realization.Space :=
  have : (sphericalHaar (padicField v) r).IsHaarMeasure := sphericalHaar_isHaar (padicField v) r
  Hecke.heckeAction (sphericalHaar (padicField v) r) (S.realization.localRepresentation v)
    (S.realization.localRepresentation_isSmooth_canonical v)
    (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra (sphericalHaar (padicField v) r)
      (sphericalOpenSubgroup (padicField v) r) (sphericalOpenSubgroup_isCompact (padicField v) r) f)

set_option maxHeartbeats 2600000 in
/-- Every spherical test acts on the entire local fixed space by the Satake character. -/
theorem kpLinearHeckeAction_apply (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (h : KPLinearSupport r V A) (w : W)
    {χ : SphericalHeckeAlgebra (padicField w.val) r →ₐ[ℂ] ℂ}
    (hχ : IsSatakeCharacter (padicField w.val) r (kpLinearParameters r V A w) χ)
    (f : SphericalHeckeAlgebra (padicField w.val) r) (x : S.realization.Space)
    (hx : x ∈ fixedVectors (S.realization.localRepresentation w.val)
      (sphericalOpenSubgroup (padicField w.val) r).toSubgroup) :
    kpLinearHeckeAction S w.val f x = χ f • x := by
  obtain ⟨Q, hV, hQ⟩ := exact_presentation S hS h
  have hs : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0}
      S.isoClass Q.spectralSystem := ⟨S, Q, rfl, rfl⟩
  have he : Q.spectralSystem.exceptional ⊆ V := hV.le
  rw [kpLinearParameters_apply S hS Q.spectralSystem he hs] at hχ
  let B := (Q.localComponent w.val).padicObject (hQ w.val).1 (hQ w.val).2
  have hb : HasSphericalHeckeSpectrum (padicField w.val) B
      (Q.spectralSystem.eigenvalues w.val (fun hw => w.property (he hw))) :=
    Q.hasSpectrum w.val (fun hw => w.property (he hw))
  obtain ⟨ω, hω, hact⟩ := exists_isSatakeCharacter_of_hasSphericalHeckeSpectrum hb
  rw [hω.unique hχ] at hact
  have : (sphericalHaar (padicField w.val) r).IsHaarMeasure :=
    sphericalHaar_isHaar (padicField w.val) r
  have hh := Hecke.cornerAction_scalar_of_isotypicPart_eq_top
    (sphericalHaar (padicField w.val) r) (Q.localComponent w.val).representation
    (Q.localComponent w.val).isSmooth_canonical (S.realization.localRepresentation w.val)
    (S.realization.localRepresentation_isSmooth_canonical w.val)
    (sphericalOpenSubgroup (padicField w.val) r) (sphericalOpenSubgroup_isCompact (padicField w.val) r)
    (Q.localComponent_isotypicPart_eq_top w.val) f (χ f)
    (fun y => DFunLike.congr_fun (hact f) y) ⟨x, hx⟩
  exact congrArg Subtype.val hh

private theorem prod_scalar {Y U : Type} [AddCommGroup U] [Module ℂ U]
    (D : Y → Module.End ℂ U) (z : Y → ℂ) (T : Module.End ℂ U)
    (h : ∀ i x, D i (T x) = z i • T x) (l : List Y) :
    (l.map D).prod * T = (l.map z).prod • T := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, List.map_cons, List.prod_cons]
    apply LinearMap.ext
    intro x
    simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul, h, smul_smul]
    rw [mul_comm]

set_option maxHeartbeats 2400000 in
/-- An ordered product of outside tests on a level-fixed range. The zero operator
needs no hypothesis about the local parameters. -/
theorem kpLinearHeckeAction_prod (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (T : Module.End ℂ S.realization.Space)
    (hT : ∀ w : W, LinearMap.range T ≤ fixedVectors (S.realization.localRepresentation w.val)
      (sphericalOpenSubgroup (padicField w.val) r).toSubgroup)
    (χ : ∀ w : W, SphericalHeckeAlgebra (padicField w.val) r →ₐ[ℂ] ℂ)
    (hχ : ∀ w : W, IsSatakeCharacter (padicField w.val) r (kpLinearParameters r V A w) (χ w))
    (f : ∀ w : W, SphericalHeckeAlgebra (padicField w.val) r) (l : List W) :
    (l.map (fun w : W => kpLinearHeckeAction S w.val (f w))).prod * T =
      (l.map (fun w : W => χ w (f w))).prod • T := by
  by_cases hz : T = 0
  · simp [hz]
  have hs := kpLinearSupport_of_range (V := V) S hS hz hT
  exact prod_scalar (fun w : W => kpLinearHeckeAction S w.val (f w)) (fun w : W => χ w (f w))
    T (fun w x => kpLinearHeckeAction_apply S hS hs w (hχ w) (f w) (T x) (hT w ⟨x, rfl⟩)) l

end Langlands.KazhdanPatterson
