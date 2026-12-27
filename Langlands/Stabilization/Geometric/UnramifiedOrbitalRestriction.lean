import Langlands.Stabilization.Geometric.UnramifiedEllipticProducts
import Langlands.Stabilization.Geometric.Descent.UnipotentHeight

/-! Restricting an orbital class when the original height condition holds. -/

noncomputable section
open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u

namespace Langlands.Stabilization.Geometric.GlobalCentralTorus

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V S : Finset (Place F)}

/-- Triviality of the character on the translation stabilizer of an
unrestricted conjugacy class. -/
def Character.Compatible (ζ : Z.Character) (a : G.Points S) : Prop :=
  ∀ (z : Z.Points S) (g : G.ComponentPoints S a.1),
    Z.embedAt S a.1 z * a.2 = MulAut.conj g a.2 → ζ.onPlaces S z = 1

namespace Character.Compatible

private theorem cancel_shift {H : Type*} [Group H] (a b x : H) (g h : H)
    (ha : MulAut.conj g a = a) (hb : MulAut.conj h b = b) (hab : Commute a b)
    (e : b * (a * MulAut.conj h x) = MulAut.conj g (a * MulAut.conj h x)) :
    b * x = MulAut.conj (h⁻¹ * g * h) x := by
  rw [map_mul, ha, ← mul_assoc, ← hab.eq, mul_assoc] at e
  have he := mul_left_cancel e
  apply (MulAut.conj h).injective
  rw [map_mul, hb, he, ← MulAut.mul_apply, ← MulAut.mul_apply,
    ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]

theorem of_mem {s : ζ.SS S} (hs : ∀ w, Sum.inl w ∈ S) {a : G.Points S}
    (ha : a ∈ s.val) : ζ.Compatible a := by
  obtain ⟨j,x,eq,_,hx⟩ := s.property
  rw [eq] at ha
  obtain ⟨t,h,rfl⟩ := ha
  intro z g e
  have ht : Commute (Z.embedAt S j t) (Z.embedAt S j z) := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  have he := cancel_shift _ _ x.val g h.val (Z.conj_embedAt j g t)
    (Z.conj_embedAt j h.val z) ht e
  obtain ⟨b,hb⟩ := (Z.heightCorrection hs).conjugator j x.val _
    (fun v => isConj_iff.mpr ⟨(h.val⁻¹ * g * h.val) v,rfl⟩)
  exact hx z ⟨b,he.trans hb.symm⟩

theorem restrict [DecidableEq (Place F)] (h : V ⊆ S) {a : G.Points S}
    (ha : ζ.Compatible a) : ζ.Compatible (G.restrictPoints h a) := by
  intro z g e
  let t : Z.Points S := fun v => if hv : v.val ∈ V then z ⟨v.val,hv⟩ else 1
  let b : G.ComponentPoints S a.1 := fun v =>
    if hv : v.val ∈ V then g ⟨v.val,hv⟩ else 1
  have he : Z.embedAt S a.1 t * a.2 = MulAut.conj b a.2 := by
    funext v
    change rationalPoints.map ((Z.localTorus v.val).embed (a.1 v)) (t v) * a.2 v =
      b v * a.2 v * (b v)⁻¹
    by_cases hv : v.val ∈ V
    · simp only [t,b,dite_eq_left hv]
      exact congrFun e ⟨v.val,hv⟩
    · simp [t,b,hv]
  have hv : (fun v : V => t ⟨v.val,h v.property⟩) = z :=
    funext fun v => dite_eq_left v.property
  have hw : (fun v : ↥(S \ V) => t ⟨v.val,Finset.sdiff_subset v.property⟩) =
      (1 : Z.Points (S \ V)) :=
    funext fun v => dite_eq_right (Finset.mem_sdiff.mp v.property).2
  have hp := ha t b he
  rwa [Character.onPlaces_restrict h, hv, hw, map_one, one_mul] at hp

end Character.Compatible

private theorem domain_of_orbit {j : G.Indices V} {x : G.ComponentPoints V j}
    (h : ∀ i z, Z.embedAt V i z ∈ Z.domain V i)
    {y : G.Points V} (hy : y ∈ Z.orbit (Z.domain V) j x)
    (hd : y.2 ∈ Z.domain V y.1) : x ∈ Z.domain V j := by
  obtain ⟨z,g,rfl⟩ := hy
  have hc : MulAut.conj g.val x ∈ Z.domain V j :=
    (Z.domain V j).mul_mem_cancel_left (h j z) |>.mp hd
  have hm := (Z.domain V j).mul_mem ((Z.domain V j).inv_mem g.property)
    ((Z.domain V j).mul_mem hc g.property)
  simpa only [MulAut.conj_apply, inv_mul_cancel_right, inv_mul_cancel_left] using hm

variable (h : V ⊆ S) (hv : ∀ w, Sum.inl w ∈ V)
    (hz : ∀ i z, Z.embedAt V i z ∈ Z.domain V i)
    (d : ζ.OrbitalClass S) {y : G.Points S} (hy : y ∈ d.val)
    (hd : (G.restrictPoints h y).2 ∈ Z.domain V (G.restrictPoints h y).1)

include hv hz hy hd in
theorem exists_original_class [DecidableEq (Place F)] :
    ∃ c : ζ.OrbitalClass V, G.restrictPoints h y ∈ c.val := by
  obtain ⟨q,j,x,s,ex,es,hj⟩ := d.property
  let i : G.Indices V := fun v => j ⟨v.val,h v.property⟩
  let a : G.ComponentPoints V i := fun v => x.val ⟨v.val,h v.property⟩
  let b : G.ComponentPoints V i := fun v => s.val ⟨v.val,h v.property⟩
  have hm : G.restrictPoints h y ∈ Z.orbit (Z.domain V) i a := by
    rw [ex, Z.orbit_product h hv (⟨j,x.val⟩ : G.Points S)] at hy
    exact hy.1
  have ha := domain_of_orbit hz hm hd
  have hj' (v : V) : ((G.localGroup v.val).component (i v)).HasSemisimplePart (a v) (b v) :=
    hj ⟨v.val,h v.property⟩
  choose u hu _ eu using fun v => (hj' v).2
  have hb : b ∈ Z.domain V i := by
    have eq : a = b * u := funext eu
    rw [eq] at ha
    exact ((Z.domain V i).mul_mem_cancel_right (Z.unipotent_mem_domain hv i u hu)).mp ha
  have hs : (⟨j,s.val⟩ : G.Points S) ∈ q.val := by
    rw [es]
    exact Z.mem_orbit _ _ _
  have he : ζ.Compatible (⟨i,b⟩ : G.Points V) :=
    (Character.Compatible.of_mem (s := q) (fun w => h (hv w)) hs).restrict h
  let p : ζ.SS V := ⟨Z.orbit (Z.domain V) i b,i,⟨b,hb⟩,rfl,fun v => (hj' v).1,
    fun z ⟨g,e⟩ => he z g.val e⟩
  exact ⟨⟨_,p,i,⟨a,ha⟩,⟨b,hb⟩,rfl,rfl,hj'⟩,hm⟩

/-- The orbital class at the original places, independent of the point
of the enlarged orbit used to define it. -/
def originalClass [DecidableEq (Place F)] : ζ.OrbitalClass V :=
  (exists_original_class h hv hz d hy hd).choose

theorem originalClass_val [DecidableEq (Place F)] :
    (originalClass h hv hz d hy hd).val = Z.fullOrbit (G.restrictPoints h y) := by
  rw [Z.fullOrbit_eq hv]
  exact (Z.orbit_eq_of_point (c := originalClass h hv hz d hy hd)
    (exists_original_class h hv hz d hy hd).choose_spec).symm

theorem mem_originalClass [DecidableEq (Place F)] {x : G.Points S} (hx : x ∈ d.val) :
    G.restrictPoints h x ∈ (originalClass h hv hz d hy hd).val := by
  rw [originalClass_val]
  apply Z.restrict_fullOrbit h
  rwa [Z.fullOrbit_eq (fun w => h (hv w)), Z.orbit_eq_of_point hy]

theorem originalClass_unique [DecidableEq (Place F)] {x : G.Points S} (hx : x ∈ d.val)
    {c : ζ.OrbitalClass V} (hc : G.restrictPoints h x ∈ c.val) :
    originalClass h hv hz d hy hd = c :=
  Subtype.ext ((Z.orbit_eq_of_point (mem_originalClass h hv hz d hy hd hx)).symm.trans
    (Z.orbit_eq_of_point hc))

end Langlands.Stabilization.Geometric.GlobalCentralTorus
