import Langlands.Stabilization.Local.TwistedRegularSpan
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalInterpolation
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower

/-! # The line of a regular orbit and extension by linearity -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe v w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {N : Type} [PartialOrder N] [Fintype N]
  {G : N → SourceSpace F} {U : ∀ g, SourceLevi (G g) M}
  {D : PointFamily.{v} U} {P : PointMeasures D}

namespace RegularSpan

private theorem proper (M : SourceSpace F) (p : Regular M.α) :
    IsProperMap (cosetOrbit (rationalTwist M.α) p.val (M.D.le p)) :=
  semisimpleOrbitProper M.G M.D.reductive M.α M.D.finiteOrder p.val
    (M.D.model p).toSemisimpleModel (M.D.le p)

private theorem closed (M : SourceSpace F) (p : Regular M.α) :
    IsClosed (pointOrbit M p.val) := by
  have e : pointOrbit M p.val =
      Set.range (cosetOrbit (rationalTwist M.α) p.val (M.D.le p)) := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨Quotient.mk _ g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      exact ⟨g, rfl⟩
  rw [e]
  exact (proper M p).isClosed_range

private theorem closed_union (R : Set L.L.regular) (hR : R.Finite) :
    IsClosed (regularOrbits L R) := by
  have e : regularOrbits L R = ⋃ r : R, pointOrbit M r.val.val.val := by
    ext x
    constructor
    · rintro ⟨r, hr, g, -, hg⟩
      exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, g, hg⟩
    · intro hx
      obtain ⟨r, g, hg⟩ := Set.mem_iUnion.mp hx
      exact ⟨r.val, r.property, g, Subgroup.mem_top _, hg⟩
  rw [e]
  let _ := hR.fintype
  exact isClosed_iUnion_of_finite fun r => closed M r.val.val

omit [CharZero F] in
private theorem carried (p : Regular M.α) (hp : M.tests.eval p ∈ sourceGeom M) :
    Carried (M := M) ⟨M.tests.eval p, hp⟩ (pointOrbit M p.val) := by
  refine ⟨⟨{p.val}, Set.finite_singleton _, ?_⟩, ?_⟩
  · rintro x ⟨a, rfl⟩
    exact ⟨p.val, rfl, a, Subgroup.mem_top _, rfl⟩
  intro f hf
  let B := rationalTwist M.α
  let g : SchwartzBruhat (rationalPoints M.G) := f
  have hz : weightedOrbit B p.val (M.D.le p) M.D.ω g = 0 := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a =>
        have ha : g (B.conj a p.val) = 0 := hf _ ⟨a, rfl⟩
        rw [descend_mk]
        exact mul_eq_zero_of_right _ ha
    · rfl
  change sqrtDiscriminant M.α p.val * ∫ q, weightedOrbit B p.val (M.D.le p) M.D.ω g q
    ∂(M.D.neutral p).ν = 0
  simp [hz]

private theorem nonzero (p : Regular M.α)
    (h : (rationalTwist M.α).centralizer p.val ≤ M.D.ω.ker) :
    M.tests.eval p ≠ 0 := by
  let s : Finset (Regular M.α) := {p}
  have eq (i : ↥s) : i.val = p := Finset.mem_singleton.mp i.property
  obtain ⟨f, -, hf⟩ := orbitalInterpolation M.D M.d s
    (fun i j _ => Subtype.ext ((eq i).trans (eq j).symm))
    (fun i => proper M i.val) (fun i => by rw [eq i]; exact h)
    (fun i => M.D.discriminant_ne_zero i.val) Set.univ isOpen_univ
    (fun _ => Set.mem_univ _) (fun _ => 1)
  have one : M.tests.eval p (M.tests.classOf f) = 1 := hf ⟨p, Finset.mem_singleton_self p⟩
  intro hz
  rw [hz, LinearMap.zero_apply] at one
  exact zero_ne_one one

private theorem orbit_line (tr : OrbitTransportLaws.{v}) (P : PointMeasures D)
    (p : rationalPoints M.G) :
    Submodule.span ℂ (P.generator '' pointOrbit M p) ≤ ℂ ∙ P.generator p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  obtain ⟨c, hc⟩ := (tr P).1 p x
  exact Submodule.mem_span_singleton.mpr ⟨_, ((tr P).2.1 p x c hc).2.symm⟩

private theorem generator (tr : OrbitTransportLaws.{v}) (ch : OrbitCharacterLaws.{v})
    (hP : P.Presentation) (p : L.L.regular) :
    P.generator p.val.val ∈ Submodule.span ℂ (regularEvaluations L) := by
  by_cases hz : P.generator p.val.val = 0
  · rw [hz]
    exact Submodule.zero_mem _
  have hh := (sourceStabilityLaws M X).1 L
  have hp := hh.1 (hh.2 p)
  let e : sourceGeom M := ⟨M.tests.eval p.val, hp⟩
  have he := hP.1 e _ (carried p.val hp)
  rw [(closed M p.val).closure_eq] at he
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (orbit_line tr P p.val.val he)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at hc
    exact nonzero p.val (((ch P).1 p.val.val).mp hz)
      (congrArg Subtype.val hc.symm)
  have hmem : e ∈ Submodule.span ℂ (regularEvaluations L) :=
    Submodule.subset_span ⟨p, rfl⟩
  rw [← hc] at hmem
  simpa only [inv_smul_smul₀ hc0] using
    (Submodule.span ℂ (regularEvaluations L)).smul_mem c⁻¹ hmem

private theorem span (tr : OrbitTransportLaws.{v}) (ch : OrbitCharacterLaws.{v})
    (hP : P.Presentation) (d : sourceGeom M) :
    d.val ∈ regularGeom L ↔ d ∈ Submodule.span ℂ (regularEvaluations L) := by
  constructor
  · rintro ⟨R, hR, hd⟩
    have hc : Carried (M := M) d (regularOrbits L R) := by
      refine ⟨⟨(fun r : L.L.regular => r.val.val) '' R, hR.image _, ?_⟩, hd⟩
      rintro x ⟨r, hr, hx⟩
      exact ⟨r.val.val, ⟨r, hr, rfl⟩, hx⟩
    have hm := hP.1 d _ hc
    rw [(closed_union R hR).closure_eq] at hm
    refine (Submodule.span_le.mpr ?_) hm
    rintro _ ⟨_, ⟨r, _, g, -, rfl⟩, rfl⟩
    obtain ⟨c, h⟩ := (tr P).1 r.val.val g
    rw [((tr P).2.1 r.val.val g c h).2]
    exact Submodule.smul_mem _ _ (generator tr ch hP r)
  · change d ∈ _ → d ∈ (regularGeom L).comap (sourceGeom M).subtype
    refine fun hd => (Submodule.span_le.mpr ?_) hd
    rintro e ⟨p, he⟩
    change e.val ∈ regularGeom L
    rw [he]
    exact ((sourceStabilityLaws M X).1 L).2 p

private theorem extend {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A B : sourceGeom M →ₗ[ℂ] W)
    (h : ∀ (p : L.L.regular) (hp : M.tests.eval p.val ∈ sourceGeom M),
      A ⟨M.tests.eval p.val, hp⟩ = B ⟨M.tests.eval p.val, hp⟩)
    (d : sourceGeom M) (hd : d ∈ Submodule.span ℂ (regularEvaluations L)) :
    A d = B d := by
  induction hd using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hval⟩ := he
    have hp : M.tests.eval p.val ∈ sourceGeom M := hval ▸ e.property
    have eq : e = ⟨M.tests.eval p.val, hp⟩ := Subtype.ext hval
    rw [eq]
    exact h p hp
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul c _ _ ha => rw [map_smul, map_smul, ha]

end RegularSpan

theorem twistedRegularSpan : TwistedRegularSpanStatement.{v,w} := by
  intro tr ch F _ _ _ _ _ X M L N _ _ _ _ G U D P hP
  have sp := RegularSpan.span (L := L) tr ch hP
  refine ⟨sp, ?_⟩
  intro t C
  constructor
  · rw [EndoscopicWeightedIdentityRegular, ((sourceStabilityLaws M X).2.2 _ _).1]
    constructor
    · intro h
      apply LinearMap.ext
      intro f
      funext p
      change C.E.integral C.stable (M.tests.eval p.val) f -
        C.invariant.integral (M.tests.eval p.val) f = 0
      rw [h _ (((sourceStabilityLaws M X).1 L).2 p), sub_self]
    · intro h δ hδ
      let d : sourceGeom M := ⟨δ, ((sourceStabilityLaws M X).1 L).1 hδ⟩
      refine RegularSpan.extend ((C.E.integral C.stable).comp (sourceGeom M).subtype)
        (C.invariant.integral.comp (sourceGeom M).subtype) ?_ d ((sp d).mp hδ)
      intro p hp
      apply LinearMap.ext
      intro f
      apply sub_eq_zero.mp
      change regularRow C f p = 0
      rw [h]
      rfl
  · intro S H O A R I hi d hd
    have hm := (sp d).mp hd
    constructor
    · intro l hl
      exact RegularSpan.extend ((R.link.IE l).comp (sourceGeom M).subtype) (I l)
        (R.proper I hi l hl) d hm
    · intro f
      let x := (sourceChart (G ⊤)).ofCompact (R.top f)
      exact ⟨RegularSpan.extend ((I ⊤).flip x)
          ((C.invariant.integral.flip f).comp (sourceGeom M).subtype)
          (fun p hp => R.atTop I hi p hp f) d hm,
        RegularSpan.extend (((R.link.IE ⊤).flip x).comp (sourceGeom M).subtype)
          (((C.E.integral C.stable).flip f).comp (sourceGeom M).subtype)
          (fun p _ => R.atTopE p f) d hm⟩

end Langlands.Stabilization.Local.Twisted
