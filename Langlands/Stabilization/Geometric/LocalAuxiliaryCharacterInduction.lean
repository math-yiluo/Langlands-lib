import Langlands.Stabilization.Geometric.LocalSourceCharacterInduction
import Langlands.Stabilization.Geometric.LocalAuxiliaryCharacter
import Langlands.Stabilization.Geometric.LocalDenseGerms

/-! # Stable induction for the full character on the auxiliary extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Classical Pointwise
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm Local Local.Weighted
open HarishChandraSchwartz TraceFormula.Ordinary
open scoped Endoscopy.SimultaneousTransfer.PointInstances

/-- The central translates of a compact set meet only finitely many
heights of a section. -/
theorem HeightSection.finite_on_translates {A B : Type*} [Group A] [TopologicalSpace A]
    [AddCommGroup B] {D : HeightChart A B} {Z : Subgroup A} {T : Set B}
    (t : HeightSection D Z T) {K : Set A} (hk : IsCompact K) :
    (T ∩ D.height '' ((Z : Set A) * K)).Finite := by
  have sel (b) (hb : b ∈ D.height '' K) : ∃ z : Z, b + D.linear (Additive.ofMul z.val) ∈ T := by
    obtain ⟨x,_,rfl⟩ := hb
    obtain ⟨z,hz⟩ := t.covers x
    exact ⟨z, by rwa [← height_mul_left]⟩
  choose! w hw using sel
  refine ((finite_height_image D hk).image
    (fun b => b + D.linear (Additive.ofMul (w b).val))).subset ?_
  rintro _ ⟨ha, _, ⟨a,ha',x,hx,rfl⟩, rfl⟩
  let z : Z := ⟨a,ha'⟩
  let v := w (D.height x)
  have hx' := mem_image_of_mem D.height hx
  have hv : D.height (v.val * x) ∈ T := by
    rw [height_mul_left]
    exact hw _ hx'
  refine ⟨_, hx', ?_⟩
  have eq := t.unique _ hv (z * v⁻¹) (by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
    exact ha)
  rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left,
    height_mul_left D v.val] at eq
  exact eq.symm

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y V : StableSpace F}
  {B A R S : Type} [AddCommGroup B] [AddCommGroup A] [AddCommGroup R] [AddCommGroup S]
  {H : AuxiliaryHeight Y B} {J : AuxiliaryHeight V R}
  {D : HeightChart (rationalPoints Y.J) A} {P : HeightChart (rationalPoints V.J) S}

namespace AuxiliaryHeight.FullCentre

variable [TotallyDisconnectedSpace (rationalPoints Y.J)] (C : FullCentre Y) (h : H.HeightComparison D)

/-- One compact class with the kernel character gives the values of a
full-character compact class on the chosen height section. -/
theorem on_section {T : Set B} (t : HeightSection H.chart C.lifts T)
    (u : C.compactOrbital h) :
    ∃ x : Y.tests.Q, ∀ p : Regular Y.φ, H.chart.height p.val ∈ T →
      Y.tests.eval p x = H.eval p u.val := by
  obtain ⟨u, g, rfl⟩ := u
  let f : C.tests D := ⟨g.val,centralCompact_le_centralAc D C.lifts C.ζ g.property⟩
  obtain ⟨K,hk,hK⟩ := (mem_centralCompact.mp g.property).2
  let s := t.finite_on_translates hk
  let v := C.values h f
  refine ⟨∑ b ∈ s.toFinset, v.val b, fun p hp => ?_⟩
  let b := H.height (H.parameter.index p)
  have hb : H.chart.height p.val = b := H.factors p.val
  rw [map_sum, Finset.sum_eq_single b]
  · exact (H.eval_slice v b p).trans (ite_eq_left rfl)
  · intro a _ ha
    exact (H.eval_slice v a p).trans (ite_eq_right (Ne.symm ha))
  · intro hn
    have hz : C.slice h f p = 0 := by
      apply Subtype.ext
      funext x
      change HeightChart.point (H.chart.height p.val) (H.chart.height x) * g.val.val x = 0
      by_contra hx
      have he : H.chart.height x = H.chart.height p.val := by
        by_contra he
        simp [HeightChart.point, he] at hx
      have ht : x ∈ tsupport g.val.val :=
        subset_closure (show x ∈ Function.support g.val.val from right_ne_zero_of_mul hx)
      exact hn (s.mem_toFinset.mpr ⟨hb ▸ hp, x, hK ht, he.trans hb⟩)
    rw [H.eval_slice v b p, ite_eq_left rfl]
    refine (C.eval_values h f p).trans ?_
    rw [hz]
    exact map_zero (Y.tests.orbital p)

end AuxiliaryHeight.FullCentre

variable [CharZero F] {L : TargetLevi Y V} (laws : DescentLaws.{0})
  (N : RestrictionParameters L H.fibres J.fibres)

namespace RestrictionParameters

/-- The stable dual restriction preserves geometric support. -/
def induce : stableGeom V →ₗ[ℂ] stableGeom Y :=
  ((L.restrict laws).dualMap.comp (stableGeom V).subtype).codRestrict _
    fun δ => N.geometric laws δ.property

theorem pairing_induce (u : H.orbital) (v : J.orbital)
    (reg : ∀ p : L.W.up.regular, J.eval p.val v = H.eval (L.W.up.ambient p) u)
    (δ : stableGeom V) :
    J.pairing δ v = H.pairing (N.induce laws δ) u := by
  let a := (Module.Dual.eval ℂ _ u).comp (H.pairing.comp (N.induce laws))
  obtain ⟨l,hl⟩ := a.exists_extend
  have eval (d : stableGeom V) : l d.val = H.value ((L.restrict laws).dualMap d.val) u :=
    LinearMap.congr_fun hl d
  refine Eq.trans ?_ (eval δ)
  refine (J.value_eq v l ?_ δ.val δ.property).2
  intro c d hd
  have hs : d ∈ J.parameter.supported {c} := by
    rw [J.parameter.supported_eq_sum (finite_singleton c), iSup_singleton]
    exact hd
  have hf : FiniteOrbits (rationalTwist V.θ) (J.fibres.Q.value ⁻¹' {c}) :=
    J.fibres.jordan.finiteOrbits (J.fibres.reps c) fun s h => by simp [h]
  have eq := eval ⟨d,stable_supported_le V J.fibres.Q hf hs⟩
  have ha := transpose_supported_image H.parameter J.parameter (L.restrict laws)
    N.continuous (fun {_} => N.project laws) (finite_singleton c) hs
  rw [image_singleton, H.parameter.supported_eq_sum (finite_singleton _), iSup_singleton] at ha
  refine Eq.trans ?_ eq.symm
  rw [AuxiliaryHeight.value, finsum_eq_single _ (H.height (N.incl c)) (H.wrong_height u ha)]
  change d _ = d (L.restrict laws _)
  refine J.germ_eq (AuxiliaryHeight.separates_common L) c ?_ d hd
  have hv := ((N.continuous.tendsto c).eventually
    (H.loc.eventually_eq (N.incl c))).comap J.parameter.index
  filter_upwards [J.eventually_slice v c, hv] with p hp hy hreg
  change H.height (N.incl (J.parameter.index p)) = H.height (N.incl c) at hy
  rw [hp, reg ⟨p,hreg⟩, L.eval laws ⟨p,hreg⟩]
  symm
  refine (H.eval_slice u (H.height (N.incl c)) (L.W.up.ambient ⟨p,hreg⟩)).trans ?_
  rw [N.regular, hy, ite_eq_left rfl]

end RestrictionParameters

namespace AuxiliaryHeight.FullCentre

variable {C : FullCentre Y} {Z : FullCentre V}
  [TotallyDisconnectedSpace (rationalPoints Y.J)]
  [TotallyDisconnectedSpace (rationalPoints V.J)]
  (h : H.HeightComparison D) (j : J.HeightComparison P)

/-- Compatibility of the full lifted centres and projected heights under
the Levi inclusion on the auxiliary groups. -/
structure Inclusion (C : FullCentre Y) (Z : FullCentre V) (L : TargetLevi Y V)
    (H : AuxiliaryHeight Y B) (J : AuxiliaryHeight V R) where
  lift : Z.lifts → C.lifts
  val : ∀ z, (lift z).val = L.W.up.chart.i z.val
  character : ∀ z, C.ζ (lift z) = Z.ζ z
  height : R → B
  point : ∀ x, height (J.chart.height x) = H.chart.height (L.W.up.chart.j x)

namespace Inclusion

variable (e : Inclusion C Z L H J) (surj : Function.Surjective e.lift)
  (smooth : IsLocallyConstant Z.ζ) (hc : Z.CompactFibres P)

omit [CharZero F] [TotallyDisconnectedSpace (rationalPoints Y.J)]
  [TotallyDisconnectedSpace (rationalPoints V.J)] in
theorem translate (z : Z.lifts) (x : rationalPoints V.J) :
    L.W.up.chart.j (z.val * x) = (e.lift z).val * L.W.up.chart.j x := by
  rw [e.val, L.W.up.origin, L.W.up.origin x, map_mul, mul_assoc]

include surj in
omit [CharZero F] [TotallyDisconnectedSpace (rationalPoints Y.J)]
  [TotallyDisconnectedSpace (rationalPoints V.J)] in
theorem section_below {T : Set B} (t : HeightSection H.chart C.lifts T) :
    ∃ W ⊆ e.height ⁻¹' T, HeightSection J.chart Z.lifts W := by
  apply HeightSection.exists_subset
  intro x
  obtain ⟨z,hz⟩ := t.covers (L.W.up.chart.j x)
  obtain ⟨w,rfl⟩ := surj z
  refine ⟨w, ?_⟩
  rw [mem_preimage, e.point, e.translate]
  exact hz

include surj smooth hc laws in
theorem constant_compact (u : C.compactOrbital h) :
    ∃ v : Z.compactOrbital j, ∀ p : L.W.up.regular,
      J.eval p.val v.val = H.eval (L.W.up.ambient p) u.val := by
  let s := selectedHeight_section H.chart C.lifts
  obtain ⟨T,hT,t⟩ := e.section_below surj s
  obtain ⟨x,hx⟩ := C.on_section h s u
  let a (p : L.W.up.regular) := H.eval (L.W.up.ambient p) u.val
  let b (p : Regular V.φ) := if hp : p ∈ L.W.up.regular then a ⟨p,hp⟩ else 0
  have shift (z : Z.lifts) (p : Regular V.φ) (hp : p ∈ L.W.up.regular) :
      Z.shift z p ∈ L.W.up.regular := by
    change Nonempty (RegularModel Y.φ (L.W.up.chart.j (z.val * p.val)))
    rw [e.translate]
    exact (C.shift (e.lift z) (L.W.up.ambient ⟨p,hp⟩)).property
  have hb : Z.RegularData L.W.up.regular b := by
    refine ⟨shift, fun z p hp => ?_⟩
    have he : L.W.up.ambient ⟨Z.shift z p, shift z p hp⟩ =
        C.shift (e.lift z) (L.W.up.ambient ⟨p,hp⟩) := Subtype.ext (e.translate z p.val)
    simp only [b, dite_eq_left hp, dite_eq_left (shift z p hp), a, he]
    exact (C.equivariant h (Submodule.inclusion (C.compactOrbital_le h) u)
      (e.lift z) (L.W.up.ambient ⟨p,hp⟩)).trans (by rw [e.character]; rfl)
  have hy (p : Regular V.φ) (hp : p ∈ L.W.up.regular) (ht : J.chart.height p.val ∈ T) :
      V.tests.eval p (L.restrict laws x) = b p := by
    have hv := hT ht
    rw [mem_preimage, e.point] at hv
    rw [show b p = a ⟨p,hp⟩ from dite_eq_left hp]
    exact (L.eval laws ⟨p,hp⟩ x).trans (hx _ hv)
  obtain ⟨v,hv,hv'⟩ := Z.realize_compact j smooth hc t hb _ hy
  exact ⟨⟨v,hv⟩, fun p => (hv' p.val p.property).trans (dite_eq_left p.property)⟩

include surj smooth hc in
theorem ker_induce :
    LinearMap.ker (Z.projectCharacter j) ≤
      LinearMap.ker ((C.projectCharacter h).rangeRestrict.comp (N.induce laws)) := by
  intro δ hδ
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  obtain ⟨v,reg⟩ := e.constant_compact laws h j surj smooth hc u
  exact (N.pairing_induce laws u.val v.val reg δ).symm.trans
    (LinearMap.congr_fun (LinearMap.mem_ker.mp hδ) v)

/-- Stable induction descended to the full-character geometric spaces. -/
def induceCharacter : Z.characterGeom j →ₗ[ℂ] C.characterGeom h :=
  ((LinearMap.ker (Z.projectCharacter j)).liftQ
    ((C.projectCharacter h).rangeRestrict.comp (N.induce laws))
    (e.ker_induce laws N h j surj smooth hc)).comp (Z.projectCharacter j).quotKerEquivRange.symm.toLinearMap

theorem induceCharacter_project (δ : stableGeom V) :
    e.induceCharacter laws N h j surj smooth hc ((Z.projectCharacter j).rangeRestrict δ) =
      (C.projectCharacter h).rangeRestrict (N.induce laws δ) := by
  let q := Z.projectCharacter j
  change (LinearMap.ker q).liftQ ((C.projectCharacter h).rangeRestrict.comp (N.induce laws))
    (e.ker_induce laws N h j surj smooth hc) (q.quotKerEquivRange.symm ⟨q δ, _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem induceCharacter_eval (u : C.orbital h) (v : Z.orbital j)
    (reg : ∀ p : L.W.up.regular, J.eval p.val v.val = H.eval (L.W.up.ambient p) u.val)
    (d : Z.characterGeom j) :
    C.extendCharacter h (e.induceCharacter laws N h j surj smooth hc d) u =
      Z.extendCharacter j d v := by
  obtain ⟨δ,rfl⟩ := LinearMap.range_eq_top.mp (Z.projectCharacter j).range_rangeRestrict d
  rw [e.induceCharacter_project, C.extendCharacter_project, Z.extendCharacter_project]
  exact (N.pairing_induce laws u.val v.val reg δ).symm

/-- A full-character class has zero constant term on each height slice
exactly when every induced full-character geometric distribution kills it. -/
theorem restrict_zero_iff (u : C.orbital h) :
    (∀ b, L.restrict laws (u.val.val b) = 0) ↔
      ∀ d, C.extendCharacter h (e.induceCharacter laws N h j surj smooth hc d) u = 0 := by
  constructor
  · intro hu d
    obtain ⟨δ,rfl⟩ := LinearMap.range_eq_top.mp (Z.projectCharacter j).range_rangeRestrict d
    rw [e.induceCharacter_project, C.extendCharacter_project]
    change (∑ᶠ b, δ.val (L.restrict laws (u.val.val b))) = 0
    exact finsum_eq_zero_of_forall_eq_zero fun b => by rw [hu, map_zero]
  · intro hu
    let A : Unit → TargetLevi Y V := fun _ => L
    suffices hu' : u.val ∈ H.cuspidal laws A from
      (H.mem_cuspidal laws A _).mp hu' ()
    apply (H.mem_cuspidal_iff_induced laws A (fun _ => J.fibres) _).mpr
    intro _ δ hd
    have he := hu ((Z.projectCharacter j).rangeRestrict ⟨δ, hd⟩)
    rw [e.induceCharacter_project, C.extendCharacter_project] at he
    exact he

end Inclusion
end AuxiliaryHeight.FullCentre
end Langlands.Stabilization.Geometric
