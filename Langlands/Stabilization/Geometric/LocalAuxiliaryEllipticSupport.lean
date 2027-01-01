import Langlands.Stabilization.Geometric.LocalAuxiliaryCharacterInduction
import Langlands.Endoscopy.SimultaneousTransfer.EllipticTransition
import Langlands.Endoscopy.SimultaneousTransfer.LeviSemisimpleDescent

/-! # Elliptic support of almost compact stable classes on an auxiliary extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local Local.Weighted HarishChandraSchwartz TraceFormula.Ordinary
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y V W : StableSpace F}
  {B R : Type} [AddCommGroup B] [AddCommGroup R] (H : AuxiliaryHeight Y B)

/-- Every height slice has elliptic support after projection from
the auxiliary extension. -/
def ellipticSupport : Submodule ℂ H.orbital :=
  ⨅ b, Y.elliptic.comap ((LinearMap.proj b).comp H.orbital.subtype)

theorem mem_ellipticSupport (u : H.orbital) :
    u ∈ H.ellipticSupport ↔ ∀ b, u.val b ∈ Y.elliptic := by
  simp only [ellipticSupport, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.proj_apply]

theorem mem_ellipticSupport_iff_regular (u : H.orbital) :
    u ∈ H.ellipticSupport ↔
      ∀ p : Regular Y.φ, H.eval p u ≠ 0 → EllipticAt Y.θ (Y.E.project p.val) := by
  rw [H.mem_ellipticSupport]
  constructor
  · intro hu p hp
    exact (Y.mem_elliptic _).mp (hu (H.height (H.parameter.index p))) p hp
  · intro hu b
    refine (Y.mem_elliptic _).mpr fun p hp => hu p fun he => hp ?_
    exact (H.eval_slice u b p).trans (by rw [he, ite_self])

variable [CharZero F] (laws : DescentLaws.{0})
  {K : Type*} {A : K → StableSpace F} {D : ∀ k, TargetLevi Y (A k)}

theorem cuspidal_le_ellipticSupport (cov : Y.Covers A D) :
    H.cuspidal laws D ≤ H.ellipticSupport := by
  intro u hu
  exact (H.mem_ellipticSupport u).mpr fun b =>
    cov.le_elliptic leviSemisimpleDescent laws ((Submodule.mem_iInf _).mpr fun k =>
      (H.mem_cuspidal laws D u).mp hu k b)

theorem cuspidal_eq_ellipticSupport (cov : Y.Covers A D)
    (proper : ∀ k, (D k).W.down.IsProper) :
    H.cuspidal laws D = H.ellipticSupport := by
  refine le_antisymm (H.cuspidal_le_ellipticSupport laws cov) ?_
  intro u hu
  exact (H.mem_cuspidal laws D u).mpr fun k b =>
    StableSpace.restrict_elliptic laws (D k) (proper k) ((H.mem_ellipticSupport u).mp hu b)

variable {H} {L : TargetLevi Y V}

/-- The dense set lies in the regular space upstairs. It need not be
dense in the image of the Levi itself. -/
theorem restrict_zero_of_dense (proper : L.W.down.IsProper)
    {Ω : Set (Regular Y.φ)} (dense : Dense Ω) {u : H.orbital}
    (ell : ∀ p ∈ Ω, H.eval p u ≠ 0 → EllipticAt Y.θ (Y.E.project p.val))
    (b : B) : L.restrict laws (u.val b) = 0 := by
  apply StableRestriction.eq_of_eval L.W V.s V.coherent V.central laws.stableSeparation
  intro r
  rw [L.eval, map_zero]
  by_contra hn
  let t := L.W.up.ambient r
  have loc : IsLocallyConstant (fun p : Regular Y.φ => Y.tests.eval p (u.val b)) := by
    obtain ⟨f,hf⟩ := Y.tests.kernel.mkQ_surjective (u.val b)
    rw [← hf]
    exact laws.locallyConstant _ _ _ _ _ _ Y.coherent Y.tori Y.s f
  have near : ∀ᶠ p : Regular Y.φ in 𝓝 t, ∃ x : rationalPoints V.J,
      ∃ g, (rationalTwist Y.φ).conj g (L.W.up.chart.j x) = p.val := by
    have h := L.W.up.near_image Y.E.innerUp r isOpen_univ (mem_univ _)
    filter_upwards [(continuous_subtype_val.tendsto t).eventually h] with p hp
    exact ⟨hp.choose, hp.choose_spec.2⟩
  obtain ⟨p,hp,he,x,g,hg⟩ := ((mem_closure_iff_frequently.mp (dense t)).and_eventually
    ((loc.eventually_eq t).and near)).exists
  have h := ell p hp fun hz => hn (he.symm.trans ((H.eval_slice u b p).trans (by rw [hz, ite_self])))
  rw [← hg, Y.E.project_conj, L.W.project] at h
  exact L.W.down.not_elliptic proper _ (EllipticAt.of_conj _ h)

/-- Transport vanishing along paired evaluations of almost compact
classes without identifying the two height groups. -/
theorem restrict_zero_of_change (proper : L.W.down.IsProper) (a : Y.Change W)
    {J : AuxiliaryHeight W R} {u : H.orbital} {v : J.orbital}
    (hv : v ∈ J.ellipticSupport)
    (paired : ∀ p q, a.I.paired Y.E W.E p q →
      J.eval q v = (a.C.weight p.val q.val : ℂ) * H.eval p u) :
    ∀ b, L.restrict laws (u.val b) = 0 := by
  have dense : Dense {p | ∃ q, a.I.paired Y.E W.E p q} :=
    (laws.paired _ _ _ _ _ _ _ _ Y.E W.E a.I).1.mono interior_subset
  apply restrict_zero_of_dense laws proper dense
  rintro p ⟨q,hq⟩ hp
  have h := (J.mem_ellipticSupport_iff_regular v).mp hv q (by
    rw [paired _ _ hq]
    exact mul_ne_zero (Units.ne_zero _) hp)
  rw [← hq.1] at h
  exact h.of_iso a.I.group (a.I.adjointAt_comp _)

namespace FullCentre.Inclusion

variable {J : AuxiliaryHeight V R} {C : FullCentre Y} {Z : FullCentre V}
  {P S : Type} [AddCommGroup P] [AddCommGroup S]
  {X : HeightChart (rationalPoints Y.J) P} {T : HeightChart (rationalPoints V.J) S}
  [TotallyDisconnectedSpace (rationalPoints Y.J)]
  [TotallyDisconnectedSpace (rationalPoints V.J)]

theorem ellipticSupport_inducedCharacter (proper : L.W.down.IsProper)
    (e : Inclusion C Z L H J) (N : RestrictionParameters L H.fibres J.fibres)
    (h : H.HeightComparison X) (j : J.HeightComparison T) (surj : Function.Surjective e.lift)
    (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres T)
    {u : C.orbital h} (hu : u.val ∈ H.ellipticSupport) :
    ∀ d, C.extendCharacter h (e.induceCharacter laws N h j surj smooth hc d) u = 0 :=
  (e.restrict_zero_iff laws N h j surj smooth hc u).mp fun b =>
    StableSpace.restrict_elliptic laws L proper ((H.mem_ellipticSupport _).mp hu b)

end FullCentre.Inclusion
end Langlands.Stabilization.Geometric.AuxiliaryHeight
