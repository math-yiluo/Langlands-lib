import Langlands.Stabilization.Geometric.LocalSourceCharacter
import Langlands.Stabilization.Geometric.LocalSourceInducedPairing
import Langlands.Stabilization.Geometric.LocalSourceTranslation
import Langlands.Stabilization.Geometric.LocalSourceTests

/-! # Induction on geometric arguments with a prescribed central character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

/-- A set meeting each central height orbit contains a section. -/
theorem HeightSection.exists_subset {A B : Type*} [Group A] [TopologicalSpace A]
    [AddCommGroup B] (D : HeightChart A B) (Z : Subgroup A) (V : Set B)
    (meets : ∀ x, ∃ z : Z, D.height (z.val * x) ∈ V) :
    ∃ T ⊆ V, HeightSection D Z T := by
  let pick (s : Set B) := if h : (s ∩ V).Nonempty then h.choose else 0
  let f (x : A) := pick (centralHeightOrbit D Z x)
  have mem (x : A) : f x ∈ centralHeightOrbit D Z x ∩ V := by
    obtain ⟨z,hz⟩ := meets x
    have h : (centralHeightOrbit D Z x ∩ V).Nonempty :=
      ⟨_, (mem_centralHeightOrbit D Z x _).mpr ⟨z,rfl⟩, hz⟩
    simp only [f, pick, dite_eq_left h]
    exact h.choose_spec
  have eq (x : A) (hx : D.height x ∈ range f) : D.height x = f x := by
    obtain ⟨y,hy⟩ := hx
    obtain ⟨z,hz⟩ := (mem_centralHeightOrbit D Z y _).mp (mem y).1
    exact hy.symm.trans (congrArg pick (centralHeightOrbit_eq D Z z (hz.trans hy)))
  refine ⟨range f, range_subset_iff.mpr fun x => (mem x).2, ?_, ?_⟩
  · intro x
    obtain ⟨z,hz⟩ := (mem_centralHeightOrbit D Z x _).mp (mem x).1
    exact ⟨z, x, hz.symm⟩
  · intro x hx z hz
    rw [eq _ hz, eq _ hx]
    exact congrArg pick (centralHeightOrbit_eq D Z (x := x) (x' := z.val * x) z rfl).symm

namespace SourceCentre

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {H : SourceHeight X} {J : SourceHeight M} {L : SourceLevi X M}
  {E : H.Evaluations} {U : J.Evaluations} {laws : DescentLaws.{0}}
  {G : SourceCentre X} {C : SourceCentre M}
  (e : Inclusion G C L) (N : ParameterInclusion L H J) (h : InductionRows L laws E U)

include e in
omit [CharZero F] in
theorem Inclusion.section_below (surj : Function.Surjective e.lift)
    {V : Set (HeightImage X.α)} (s : HeightSection (twistedHeight X.α) G.Z V) :
    ∃ T ⊆ leviHeight L.L ⁻¹' V, HeightSection (twistedHeight M.α) C.Z T := by
  apply HeightSection.exists_subset
  intro x
  obtain ⟨z,hz⟩ := s.covers (L.L.chart.j x)
  obtain ⟨w,rfl⟩ := surj z
  refine ⟨w, ?_⟩
  rw [mem_preimage, leviHeight_point, L.L.origin, map_mul, mul_assoc, ← L.L.origin, ← e.val]
  exact hz

include e h in
/-- On the common regular set, restriction of a compact central test has
a compact central representative on the Levi. -/
theorem Inclusion.constant_compact (surj : Function.Surjective e.lift)
    (hg : G.Compatible E) (hc : C.Compatible U) (f : G.compactTests) :
    ∃ g : C.compactTests, ∀ p : L.L.regular,
      U.eval p.val (C.values (C.includeCompact g)) =
        E.eval (L.L.ambient p) (G.values (G.includeCompact f)) := by
  let s := selectedHeight_section (twistedHeight X.α) G.Z
  obtain ⟨T,hT,t⟩ := e.section_below surj s
  let a (p : L.L.regular) := E.eval (L.L.ambient p) (G.values (G.includeCompact f))
  let b (p : Regular M.α) := if hp : p ∈ L.L.regular then a ⟨p,hp⟩ else 0
  have hb : C.RegularData L.L.regular b := by
    refine ⟨e.shift_mem, fun z p hp => ?_⟩
    have he : L.L.ambient ⟨C.shift z p, e.shift_mem z p hp⟩ =
        G.shift (e.lift z) (L.L.ambient ⟨p,hp⟩) := Subtype.ext (e.point z p)
    simp only [b, dite_eq_left hp, dite_eq_left (e.shift_mem z p hp), a, he, G.equivariant E hg,
      e.character]
  have hy (p : Regular M.α) (hp : p ∈ L.L.regular)
      (ht : (twistedHeight M.α).height p.val ∈ T) :
      U.row p (L.constant laws (G.sectionClass s f)) = b p := by
    have hv := hT ht
    rw [mem_preimage, leviHeight_point] at hv
    refine (LinearMap.congr_fun (h.induced ⟨p,hp⟩) _).trans ?_
    change (twistedHeight X.α).height (L.L.ambient ⟨p,hp⟩).val ∈
      range (selectedHeight (twistedHeight X.α) G.Z) at hv
    rw [G.section_row s E, ite_eq_left hv, show b p = a ⟨p,hp⟩ from dite_eq_left hp]
  obtain ⟨g,hg'⟩ := C.realize_compact U hc t hb (L.constant laws (G.sectionClass s f)) hy
  exact ⟨g, fun p => (hg' p.val p.property).trans (dite_eq_left p.property)⟩

include N h in
/-- Regular agreement with a constant term gives agreement on every
induced geometric distribution, including singular ones. -/
theorem InductionRows.form_induce (f : G.tests) (g : C.tests)
    (reg : ∀ p : L.L.regular, U.eval p.val (C.values g) = E.eval (L.L.ambient p) (G.values f))
    (δ : arguments U) :
    C.form U δ ((C.orbitals U).classOf g) =
      G.form E (h.induce N δ) ((G.orbitals E).classOf f) := by
  let v := (Module.Dual.eval ℂ _ ((G.orbitals E).classOf f)).comp
    ((G.form E).comp (h.induce N))
  obtain ⟨l,hl⟩ := v.exists_extend
  have eval (d : arguments U) : l d.val = value ((L.constant laws).dualMap d.val)
      (G.values f) := LinearMap.congr_fun hl d
  refine Eq.trans ?_ (eval δ)
  refine (U.value_eq (C.values g) l ?_ δ.property.2 δ.property.1).2
  intro c d hd hδ
  let y := H.height (N.incl c.val)
  have eq := eval ⟨d,hd,hδ.1⟩
  have hs : d ∈ J.parameter.supported {c.val} := (J.supported c).ge hδ
  have ha := transpose_supported_image H.parameter J.parameter (L.constant laws)
    N.continuous (fun {_} => N.project laws) (finite_singleton c.val) hs
  rw [image_singleton, H.parameter.supported_eq_sum (finite_singleton _), iSup_singleton] at ha
  have one (b) (hb : b ≠ y) :
      (L.constant laws).dualMap d (sourceComponent X b (G.values f)) = 0 := by
    rw [H.slice _ _ ha]
    simp [point, show H.height (N.incl c.val) ≠ b from Ne.symm hb]
  refine Eq.trans ?_ eq.symm
  rw [value, finsum_eq_single _ y one]
  apply U.fibre_ext L h.separates c _ hd hδ
  erw [sourceRegularNear, eventually_inf_principal, regularNear_singleton]
  have hv := ((N.continuous.tendsto c.val).eventually
    (H.loc.eventually_eq (N.incl c.val))).comap J.parameter.index
  filter_upwards [U.eventually_component (C.values g) c.val, hv] with p hp hy hreg
  change H.height (N.incl (J.parameter.index p)) = y at hy
  rw [hp, reg ⟨p,hreg⟩]
  symm
  refine (LinearMap.congr_fun (h.induced ⟨p,hreg⟩) (sourceComponent X y (G.values f))).trans ?_
  refine (E.eval_component (L.L.ambient ⟨p,hreg⟩) (G.values f) y).trans ?_
  rw [N.regular, hy, point, ite_eq_left rfl, one_mul]

namespace InductionRows

variable (surj : Function.Surjective e.lift) (hg : G.Compatible E) (hc : C.Compatible U)

include N h surj hg hc in
theorem ker_induce :
    LinearMap.ker (C.projectCharacter U) ≤
      LinearMap.ker ((G.projectCharacter E).rangeRestrict.comp (h.induce N)) := by
  intro δ hδ
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  obtain ⟨g, reg⟩ := e.constant_compact h surj hg hc f
  exact (h.form_induce N (G.includeCompact f) (C.includeCompact g) reg δ).symm.trans
    (LinearMap.congr_fun (LinearMap.mem_ker.mp hδ) g)

/-- Induction on geometric distributions projected to the central character. -/
def induceCharacter : C.characterGeom U →ₗ[ℂ] G.characterGeom E :=
  ((LinearMap.ker (C.projectCharacter U)).liftQ
    ((G.projectCharacter E).rangeRestrict.comp (h.induce N))
    (h.ker_induce e N surj hg hc)).comp (C.projectCharacter U).quotKerEquivRange.symm.toLinearMap

theorem induceCharacter_project (δ : arguments U) :
    h.induceCharacter e N surj hg hc ((C.projectCharacter U).rangeRestrict δ) =
      (G.projectCharacter E).rangeRestrict (h.induce N δ) := by
  let q := C.projectCharacter U
  change (LinearMap.ker q).liftQ ((G.projectCharacter E).rangeRestrict.comp (h.induce N))
    (h.ker_induce e N surj hg hc) (q.quotKerEquivRange.symm ⟨q δ, _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem induceCharacter_eval (f : G.tests) (g : C.tests)
    (reg : ∀ p : L.L.regular, U.eval p.val (C.values g) = E.eval (L.L.ambient p) (G.values f))
    (d : C.characterGeom U) :
    G.extendCharacter E (h.induceCharacter e N surj hg hc d) ((G.orbitals E).classOf f) =
      C.extendCharacter U d ((C.orbitals U).classOf g) := by
  obtain ⟨δ,rfl⟩ := LinearMap.range_eq_top.mp (C.projectCharacter U).range_rangeRestrict d
  rw [h.induceCharacter_project, G.extendCharacter_project, C.extendCharacter_project]
  exact (h.form_induce N f g reg δ).symm

end InductionRows

variable {K : Type*} {M' : K → SourceSpace F} {D : ∀ k, SourceLevi X (M' k)}
  {J' : ∀ k, SourceHeight (M' k)} {U' : ∀ k, (J' k).Evaluations}
  {C' : ∀ k, SourceCentre (M' k)}
  (i : ∀ k, Inclusion G (C' k) (D k))
  (n : ∀ k, ParameterInclusion (D k) H (J' k))
  (r : ∀ k, InductionRows (D k) laws E (U' k))
  (hs : ∀ k, Function.Surjective (i k).lift)
  (hg : G.Compatible E) (hc : ∀ k, (C' k).Compatible (U' k))

theorem cuspidal_iff_inducedCharacter (u : (G.orbitals E).Q) :
    u ∈ G.cuspidal E D ↔ ∀ k d, G.extendCharacter E
      ((r k).induceCharacter (i k) (n k) (hs k) hg (hc k) d) u = 0 := by
  rw [cuspidal_iff_induced n r G]
  constructor
  · intro hu k d
    obtain ⟨δ,rfl⟩ := LinearMap.range_eq_top.mp
      ((C' k).projectCharacter (U' k)).range_rangeRestrict d
    rw [(r k).induceCharacter_project, G.extendCharacter_project]
    exact hu k δ
  · intro hu k δ
    have hz := hu k (((C' k).projectCharacter (U' k)).rangeRestrict δ)
    rw [(r k).induceCharacter_project, G.extendCharacter_project] at hz
    exact hz

end SourceCentre
end Langlands.Stabilization.Geometric
