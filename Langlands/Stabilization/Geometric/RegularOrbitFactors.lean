import Langlands.Stabilization.Geometric.UnramifiedRegularProducts
import Langlands.Stabilization.Geometric.CentralHeightProof
import Langlands.Stabilization.Geometric.UnipotentOrbitalFiniteness
import Langlands.Stabilization.Geometric.UnramifiedOrbitProducts

/-! Place projections of the ordinary classes in a regular stable sum. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.GroupScheme CategoryTheory _root_.AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.RegularOrbit

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} {V : Finset (Place F)}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {c d : ζ.OrbitalClass V} {x y : M.Points V}

def atPlace (w : V) (x : M.Points V) : (M.localGroup w.val).toMultipleGroup.points :=
  ⟨x.1 w, x.2 w⟩

def projection (w : V) (c : ζ.OrbitalClass V) := atPlace w '' c.val

theorem in_domain (hx : x ∈ c.val) : x.2 ∈ W.domain V x.1 := by
  obtain ⟨_,j,a,_,hc,_⟩ := c.property
  rw [hc] at hx
  obtain ⟨z,g,rfl⟩ := hx
  exact (W.domain V j).mul_mem ((centralHeight W).2.2.2 V j z)
    ((W.domain V j).mul_mem ((W.domain V j).mul_mem g.property a.property)
      ((W.domain V j).inv_mem g.property))

include hV in
theorem mem_iff : x ∈ c.val ↔ ∀ w : V, atPlace w x ∈ projection w c := by
  refine ⟨fun hx w => ⟨x,hx,rfl⟩, ?_⟩
  intro h
  obtain ⟨_,j,a,_,hc,_⟩ := c.property
  have hs (w : V) : ∃ (z : W.Points V) (g : W.domain V j),
      atPlace w x = atPlace w ⟨j, W.embedAt V j z * MulAut.conj g.val a.val⟩ := by
    obtain ⟨y,hy,he⟩ := h w
    rw [hc] at hy
    obtain ⟨z,g,rfl⟩ := hy
    exact ⟨z,g,he.symm⟩
  choose z g he using hs
  let pack : (∀ w : V, (M.localGroup w.val).toMultipleGroup.points) → M.Points V :=
    fun t => ⟨fun w => (t w).1, fun w => (t w).2⟩
  rw [hc, ← W.fullOrbit_eq hV (⟨j,a.val⟩ : M.Points V)]
  exact ⟨fun w => z w w, ⟨fun w => (g w).val w, trivial⟩, congrArg pack (funext he)⟩

def localOrbit (W : GlobalCentralTorus M) (w : V)
    (p : (M.localGroup w.val).toMultipleGroup.points) :
    Set (M.localGroup w.val).toMultipleGroup.points :=
  {q | ∃ (z : W.LocalPoints w.val) (g : ((M.localGroup w.val).component p.1).points),
    q = ⟨p.1, rationalPoints.map ((W.localTorus w.val).embed p.1) z * MulAut.conj g p.2⟩}

include hV in
theorem projection_eq (w : V) (hx : x ∈ c.val) :
    projection w c = localOrbit W w (atPlace w x) := by
  have he : W.fullOrbit x = c.val := (W.fullOrbit_eq hV x).trans (W.orbit_eq_of_point hx)
  unfold projection
  rw [← he]
  ext p
  constructor
  · rintro ⟨_, ⟨z,g,rfl⟩,rfl⟩
    exact ⟨z w, g.val w, rfl⟩
  rintro ⟨z,g,rfl⟩
  let Z : W.Points V := Function.update 1 w z
  let g' : ((M.localGroup w.val).component (x.1 w)).points := g
  let G : ∀ v : V, ((M.localGroup v.val).component (x.1 v)).points :=
    Function.update (fun _ => 1) w g'
  refine ⟨_, ⟨Z,⟨G,trivial⟩,rfl⟩,?_⟩
  change (⟨x.1 w, rationalPoints.map ((W.localTorus w.val).embed (x.1 w)) (Z w) *
    MulAut.conj (G w) (x.2 w)⟩ : (M.localGroup w.val).toMultipleGroup.points) = _
  have hg : G w = g' := Function.update_self ..
  have hz : Z w = z := Function.update_self ..
  rw [hg,hz]
  rfl

include hV in
theorem projection_eq_of_mem (w : V) {p : (M.localGroup w.val).toMultipleGroup.points}
    (hc : p ∈ projection w c) (hd : p ∈ projection w d) : projection w c = projection w d := by
  obtain ⟨a,ha,rfl⟩ := hc
  obtain ⟨b,hb,h⟩ := hd
  rw [projection_eq hV w ha, projection_eq hV w hb, h]

variable (δ : ζ.RegularStableClass V)

/-- The local ordinary orbits occurring in the stable sum, without repetitions. -/
def factors (w : V) := δ.orbits.image (projection w)

theorem assemble (hd : x.2 ∈ W.domain V x.1)
    (h : ∀ w : V, ∃ c ∈ δ.orbits, atPlace w x ∈ projection w c) :
    ∃! c : ↥δ.orbits, x ∈ c.val.val := by
  have hr : W.RegularModTorus x := by
    intro w
    obtain ⟨c,hc,y,hy,he⟩ := h w
    let P (p : (M.localGroup w.val).toMultipleGroup.points) : Prop :=
      ((M.localGroup w.val).component p.1).StronglyRegular p.2 ∧
      let a : barSpec (AtPlace F w.val) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of (AtPlace F w.val)))) :=
        Over.homMk (barSpec (AtPlace F w.val)).hom
      ∀ t : barSpec (AtPlace F w.val) ⟶ (W.localTorus w.val).Z.toGrp.X,
        IsConj (a ≫ p.2)
          ((t ≫ ((W.localTorus w.val).embed p.1).hom.hom) * (a ≫ p.2)) → t = 1
    exact (congrArg P he).mp (δ.regular c hc y hy w)
  obtain ⟨a,ha⟩ := hr.exists_class hd ζ
  obtain ⟨b,hb⟩ := δ.nonempty
  obtain ⟨_,k,u,_,he,_⟩ := b.property
  have hu : (⟨k,u.val⟩ : M.Points V) ∈ b.val := by
    rw [he]
    exact ⟨1,1,by simp⟩
  have hs : W.StableRelated (⟨k,u.val⟩ : M.Points V) x := by
    intro w
    obtain ⟨c,hc,y,hy,hyx⟩ := h w
    let P (p : (M.localGroup w.val).toMultipleGroup.points) :=
      ∃ t : W.LocalPoints w.val, (M.localGroup w.val).toMultipleGroup.GeometricallyConjugate
        (i := k w) (j := p.1) (u.val w)
        (rationalPoints.map ((W.localTorus w.val).embed p.1) t * p.2)
    exact (congrArg P hyx).mp (δ.related b hb _ hu c hc y hy w)
  refine ⟨⟨a,δ.complete b hb _ hu a x ha hs⟩,ha,?_⟩
  intro c hc
  exact Subtype.ext (Subtype.ext ((W.orbit_eq_of_point hc).symm.trans (W.orbit_eq_of_point ha)))

abbrev Box := ∀ w : V, ↥(factors δ w)

/-- The quotient height constraint on a choice of one local orbit per place. -/
def Admissible (p : Box δ) : Prop :=
  ∃ x : M.Points V, x.2 ∈ W.domain V x.1 ∧ ∀ w : V, atPlace w x ∈ (p w).val

def project (c : ↥δ.orbits) : Box δ :=
  fun w => ⟨projection w c.val, Finset.mem_image.mpr ⟨c.val,c.property,rfl⟩⟩

theorem project_admissible (c : ↥δ.orbits) : Admissible δ (project δ c) := by
  obtain ⟨_,j,a,_,hc,_⟩ := c.val.property
  have hx : (⟨j,a.val⟩ : M.Points V) ∈ c.val.val := by
    rw [hc]
    exact ⟨1,1,by simp⟩
  exact ⟨⟨j,a.val⟩, a.property, fun w => ⟨_, hx, rfl⟩⟩

include hV in
theorem project_injective : Function.Injective (project δ) := by
  intro a b he
  apply Subtype.ext
  apply Subtype.ext
  ext x
  rw [mem_iff hV, mem_iff hV]
  exact forall_congr' fun w => by
    change atPlace w x ∈ (project δ a w).val ↔ atPlace w x ∈ (project δ b w).val
    rw [he]

include hV in
theorem admissible_iff (p : Box δ) :
    Admissible δ p ↔ ∃ c : ↥δ.orbits, project δ c = p := by
  constructor
  · rintro ⟨x,hd,hx⟩
    obtain ⟨a,ha,_⟩ := assemble δ hd (by
      intro w
      obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (p w).property
      exact ⟨b,hb,he.symm ▸ hx w⟩)
    refine ⟨a,funext fun w => Subtype.ext ?_⟩
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (p w).property
    exact (projection_eq_of_mem hV w (c := a.val) (d := b) ⟨x,ha,rfl⟩
      (he.symm ▸ hx w)).trans he
  · rintro ⟨c,rfl⟩
    exact project_admissible δ c

/-- Decomposition of a regular stable sum into admissible combinations
of the local ordinary orbits. -/
def factorEquiv (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    ↥δ.orbits ≃ {p : Box δ // Admissible δ p} :=
  Equiv.ofBijective (fun c => ⟨project δ c,project_admissible δ c⟩)
    ⟨fun _ _ h => project_injective hV δ (congrArg Subtype.val h), by
      intro p
      obtain ⟨c,hc⟩ := (admissible_iff hV δ p.val).mp p.property
      exact ⟨c,Subtype.ext hc⟩⟩

end Langlands.Stabilization.Geometric.RegularOrbit
