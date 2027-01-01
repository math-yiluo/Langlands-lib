import Langlands.Representation.CuspidalInduction.PointAssembly

/-! The sum of the actual inclusion maps over the orbit quotient. -/
noncomputable section
namespace CuspidalInduction.SeparatedFamily
open Langlands Langlands.Induction MulAction DirectSum
open scoped Classical
universe k u t w
variable {κ : Type k} [Field κ] {G : Type u} [Group G]
    {X : Type t} [MulAction G X] {V : Type w} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {P : X → Module.End κ V}
    (s : SeparatedFamily π P)

variable [TopologicalSpace G] [IsTopologicalGroup G]
    (op : ∀ x : X, IsOpen (stabilizer G x : Set G))

theorem orbit_mem (x : Active P) (f : CompactFunctions (stabilizer G x.val)
    (s.fiber x.val).toRepresentation) :
    inducedInclusion π _ (op x.val) (s.fiber x.val) f ∈ s.generated.toSubmodule := by
  let H := stabilizer G x.val
  let U := s.fiber x.val
  unfold inducedInclusion
  rw [cosetSum_apply, finsum_eq_sum _ (hasFiniteSupport_cosetTerm H (op x.val) π
    U.toRepresentation (inclusion π H U) f)]
  refine Submodule.sum_mem _ fun q _ => ?_
  obtain ⟨g,rfl⟩ := Quotient.exists_rep q
  change π g⁻¹ (eval H U.toRepresentation f.val g).val ∈ s.generated.toSubmodule
  exact s.generated.apply_mem_toSubmodule _
    (s.mem_generated x (eval H U.toRepresentation f.val g).property)

theorem orbit_vanish (x : Active P) (y : X) (hn : ∀ g : G, g • x.val ≠ y)
    (f : CompactFunctions (stabilizer G x.val) (s.fiber x.val).toRepresentation) :
    P y (inducedInclusion π _ (op x.val) (s.fiber x.val) f) = 0 := by
  let H := stabilizer G x.val
  let U := s.fiber x.val
  unfold inducedInclusion
  rw [cosetSum_apply, map_finsum _ (hasFiniteSupport_cosetTerm H (op x.val) π
    U.toRepresentation (inclusion π H U) f)]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  obtain ⟨g,rfl⟩ := Quotient.exists_rep q
  exact (s.separates x.val).kills y g⁻¹ _ (eval H U.toRepresentation f.val g).property (hn _)

theorem translate_in_image (sm : IsSmooth π) (x : Active P) (g : G) :
    (P (g • x.val)).range ≤ (inducedInclusion π _ (op x.val) (s.fiber x.val)).toLinearMap.range := by
  rw [← s.translate]
  rintro _ ⟨v,hv,rfl⟩
  let H := stabilizer G x.val
  let U := s.fiber x.val
  let f := unitFunction H (op x.val) U.toRepresentation (smooth_subspace sm U) ⟨v,hv⟩
  have e : inducedInclusion π _ (op x.val) (s.fiber x.val) f = v :=
    cosetSum_comp_unitMap H (op x.val) π U.toRepresentation
      (smooth_subspace sm U) (inclusion π H U) ⟨v,hv⟩
  exact ⟨compactInduced H U.toRepresentation g f,
    ((inducedInclusion π _ (op x.val) (s.fiber x.val)).isIntertwining _ _ g f).trans (congrArg (π g) e)⟩

theorem orbit_injective (x : Active P) :
    Function.Injective (inducedInclusion π _ (op x.val) (s.fiber x.val)) := by
  intro f t h
  apply compactFunctions_ext
  intro g
  have e := (recover_value (op x.val) _ (s.separates x.val) f g).symm.trans
    ((congrArg (P (g⁻¹ • x.val)) h).trans (recover_value (op x.val) _ (s.separates x.val) t g))
  apply Subtype.ext
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply] using congrArg (π g) e

variable (r : OrbitSection G P)

def addOrbits : s.OrbitSum r →ₗ[κ] V :=
  DirectSum.toModule κ _ _ (fun i : ActiveOrbits G P =>
    (inducedInclusion π _ (op (r.val i).val) (s.fiber (r.val i).val)).toLinearMap)

theorem addOrbits_lof (i : ActiveOrbits G P) (f : s.OrbitSpace r i) :
    s.addOrbits op r (lof κ _ (s.OrbitSpace r) i f) =
      inducedInclusion π _ (op (r.val i).val) (s.fiber (r.val i).val) f := by
  unfold addOrbits
  rw [toModule_lof]
  rfl

set_option maxHeartbeats 800000 in
theorem addOrbits_equivariant (g : G) (f : s.OrbitSum r) :
    s.addOrbits op r (s.orbitAction r g f) = π g (s.addOrbits op r f) := by
  induction f using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | of i u =>
    change s.addOrbits op r (DirectSum.lmap
      (fun j => compactInduced (stabilizer G (r.val j).val) (s.fiber (r.val j).val).toRepresentation g)
      (lof κ _ (s.OrbitSpace r) i u)) = π g (s.addOrbits op r (lof κ _ (s.OrbitSpace r) i u))
    rw [lmap_lof,addOrbits_lof,addOrbits_lof]
    exact (inducedInclusion π _ (op (r.val i).val) (s.fiber (r.val i).val)).isIntertwining _ _ g u

set_option maxHeartbeats 800000 in
theorem recover_orbit (i : ActiveOrbits G P) (g : G) (f : s.OrbitSum r) :
    P (g • (r.val i).val) (s.addOrbits op r f) =
      π g ((LeftModel.invert _ (op (r.val i).val) (s.fiber (r.val i).val).toRepresentation
        (f i)).val g).val := by
  induction f using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero]; exact (map_zero (π g)).symm
  | add a b ha hb =>
    simp only [map_add,ha,hb]
    rw [← map_add (π g)]
    rfl
  | of j u =>
    rw [show of (s.OrbitSpace r) j u = lof κ _ _ j u from rfl,addOrbits_lof,lof_eq_of]
    by_cases h : i = j
    · subst j
      rw [of_eq_same]
      have e := recover_value (op (r.val i).val) _ (s.separates (r.val i).val) u g⁻¹
      rw [inv_inv] at e
      exact e
    rw [of_eq_of_ne _ _ _ h]
    have hn : ∀ k : G, k • (r.val j).val ≠ g • (r.val i).val := by
      intro k he
      apply h
      have eq : (Quotient.mk _ (r.val i) : ActiveOrbits G P) = Quotient.mk _ (r.val j) :=
        Quotient.sound (show ∃ a : G, a • (r.val j).val = (r.val i).val from
          ⟨g⁻¹ * k, by rw [mul_smul,he,inv_smul_smul]⟩)
      exact (r.property i).symm.trans (eq.trans (r.property j))
    rw [s.orbit_vanish op _ _ hn]
    exact (map_zero (π g)).symm

theorem addOrbits_injective : Function.Injective (s.addOrbits op r) := by
  intro f t h
  apply DirectSum.ext
  intro i
  apply LeftModel.invert_injective _ (op (r.val i).val) (s.fiber (r.val i).val).toRepresentation
  apply Subtype.ext
  funext g
  apply Subtype.ext
  have e := (s.recover_orbit op r i g f).symm.trans
    ((congrArg (P (g • (r.val i).val)) h).trans (s.recover_orbit op r i g t))
  simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply] using congrArg (π g⁻¹) e

set_option maxHeartbeats 600000 in
theorem addOrbits_range (sm : IsSmooth π) :
    (s.addOrbits op r).range = s.generated.toSubmodule := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    induction f using DirectSum.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb =>
      simpa only [map_add] using (show s.addOrbits op r a + s.addOrbits op r b ∈
        s.generated.toSubmodule from Submodule.add_mem _ ha hb)
    | of i u =>
      rw [show of (s.OrbitSpace r) i u = lof κ _ _ i u from rfl, addOrbits_lof]
      exact s.orbit_mem op _ _
  · refine iSup_le fun y => ?_
    let i : ActiveOrbits G P := Quotient.mk _ y
    have h : ∃ g : G, g • (r.val i).val = y.val := Quotient.exact (r.property i).symm
    obtain ⟨g,hg⟩ := h
    intro v hv
    have hv' : v ∈ (P (g • (r.val i).val)).range := by rw [hg]; exact hv
    obtain ⟨f,hf⟩ := s.translate_in_image op sm (r.val i) g hv'
    exact ⟨lof κ _ (s.OrbitSpace r) i f,(s.addOrbits_lof op r i f).trans hf⟩

theorem orbit_equivalence (sm : IsSmooth π) :
    ∃ C : (s.orbitAction r).Equiv s.generated.toRepresentation,
      ∀ f, (C f).val = s.addOrbits op r f := by
  let e := (LinearEquiv.ofInjective _ (s.addOrbits_injective op r)).trans
    (LinearEquiv.ofEq _ _ (s.addOrbits_range op r sm))
  have he : ∀ g, e.toLinearMap ∘ₗ (s.orbitAction r g) =
      (s.generated.toRepresentation g) ∘ₗ e.toLinearMap := by
    intro g
    apply LinearMap.ext
    exact fun f => Subtype.ext (s.addOrbits_equivariant op r g f)
  exact ⟨Representation.Equiv.mk e he,fun _ => rfl⟩

set_option maxHeartbeats 800000 in
theorem decomposes (sm : IsSmooth π) : s.Decomposes op := by
  obtain ⟨ρ,B,hB,hB',act⟩ := s.point_action
  refine ⟨ρ,B,s.smooth_via_generated sm B,hB,hB',act,?_⟩
  intro r
  obtain ⟨C,hC⟩ := s.orbit_equivalence op r sm
  let A := C.trans B.symm
  have coord (f : s.OrbitSum r) (i : ActiveOrbits G P) (g : G) :
      (A f (s.movePoint g (r.val i))).val =
        π g ((LeftModel.invert _ (op (r.val i).val) (s.fiber (r.val i).val).toRepresentation
          (f i)).val g).val := by
    change (B.symm (C f) (s.movePoint g (r.val i))).val = _
    rw [hB',hC]
    exact s.recover_orbit op r i g f
  refine ⟨s.smooth_via_generated sm C,A,?_,coord,?_⟩
  · intro i f
    change (B (B.symm (C _))).val = _
    rw [B.apply_symm_apply,hC,addOrbits_lof]
  · intro a i g
    have h := coord (A.symm a) i g
    rw [A.apply_symm_apply] at h
    simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] using congrArg (π g⁻¹) h.symm

set_option maxHeartbeats 1400000 in
/-- Changing representatives commutes with inclusion and acts by the left
coordinate formula for every transporter, without picking transporters. -/
theorem change_section (sm : IsSmooth π) (r' : OrbitSection G P) :
    ∃ T : (s.orbitAction r).Equiv (s.orbitAction r'),
      (∀ f, s.addOrbits op r' (T f) = s.addOrbits op r f) ∧
      ∀ f i (h : G), h • (r.val i).val = (r'.val i).val → ∀ g : G,
        ((LeftModel.invert _ (op (r'.val i).val) (s.fiber (r'.val i).val).toRepresentation
          (T f i)).val g).val =
        π h ((LeftModel.invert _ (op (r.val i).val) (s.fiber (r.val i).val).toRepresentation
          (f i)).val (g*h)).val := by
  obtain ⟨C,hC⟩ := s.orbit_equivalence op r sm
  obtain ⟨D,hD⟩ := s.orbit_equivalence op r' sm
  let T := C.trans D.symm
  have eq (f : s.OrbitSum r) : s.addOrbits op r' (T f) = s.addOrbits op r f := by
    rw [← hD,← hC]
    exact congrArg Subtype.val (D.apply_symm_apply (C f))
  refine ⟨T,eq,?_⟩
  intro f i h hh g
  have a := s.recover_orbit op r' i g (T f)
  have b := s.recover_orbit op r i (g*h) f
  rw [eq] at a
  rw [mul_smul,hh,map_mul,Module.End.mul_apply] at b
  have cancel : Function.Injective (π g) := by
    refine Function.LeftInverse.injective (g := π g⁻¹) ?_
    intro v
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  exact cancel (a.symm.trans b)

end CuspidalInduction.SeparatedFamily
