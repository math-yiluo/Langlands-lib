import Langlands.Stabilization.Geometric.Descent.RationalClasses
import Langlands.Stabilization.Geometric.DistributionBasis

/-! # The rational semisimple fibre over a local distribution class -/

noncomputable section

open Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}

namespace GlobalCentralExtension

variable (q : GlobalCentralExtension G Q) (S : Finset (Place F)) (j : G.Indices S)

/-- The tuple of components in the quotient. -/
def indicesAt : Q.Indices S :=
  fun v => (q.localExtension v.val).index (j v)

theorem indicesAt_injective : Function.Injective (q.indicesAt S) := by
  intro j k h
  exact funext fun v => (q.localExtension v.val).bijective.1 (congrFun h v)

theorem indicesAt_indices (i : G.Index) :
    q.indicesAt S (G.indices S i) = Q.indices S (q.index i) :=
  funext fun v => (q.localizes v.val i).choose

/-- Apply the localized quotient maps on one tuple of components. -/
def pointsAt : G.ComponentPoints S j →* Q.ComponentPoints S (q.indicesAt S j) :=
  MonoidHom.pi fun v : S =>
    (rationalPoints.map ((q.localExtension v.val).map (j v))).comp
      (Pi.evalMonoidHom (fun w : S => ((G.localGroup w.val).component (j w)).points) v)

theorem pointsAt_surjective : Function.Surjective (q.pointsAt S j) := by
  intro y
  choose x hx using fun v : S =>
    ((q.localExtension v.val).componentQuotient (j v)).surjective (y v)
  exact ⟨x, funext hx⟩

theorem pointsAt_ker :
    (q.pointsAt S j).ker = (q.globalKernel.embedAt S j).range := by
  have localKer (v : S) :
      (rationalPoints.map ((q.localExtension v.val).map (j v))).ker =
      (rationalPoints.map ((q.globalKernel.localTorus v.val).embed (j v))).range := by
    rw [((q.localExtension v.val).componentQuotient (j v)).kernel, q.localKernel_eq]
  ext x
  constructor
  · intro hx
    have h (v : S) : x v ∈
        (rationalPoints.map ((q.globalKernel.localTorus v.val).embed (j v))).range := by
      rw [← localKer, MonoidHom.mem_ker]
      exact congrFun (MonoidHom.mem_ker.mp hx) v
    choose z hz using h
    exact ⟨z, funext hz⟩
  · rintro ⟨z, rfl⟩
    rw [MonoidHom.mem_ker]
    funext v
    exact MonoidHom.mem_ker.mp ((localKer v).symm ▸
      (show q.globalKernel.embedAt S j z v ∈
        (rationalPoints.map ((q.globalKernel.localTorus v.val).embed (j v))).range from
          ⟨z v, rfl⟩))

theorem pointsAt_embedAt (z : q.globalKernel.Points S) :
    q.pointsAt S j (q.globalKernel.embedAt S j z) = 1 := by
  rw [← MonoidHom.mem_ker, q.pointsAt_ker]
  exact ⟨z, rfl⟩

end GlobalCentralExtension

namespace Descent

/-- Conjugacy classes over the finite product, retaining the component label. -/
abbrev LocalComponentClasses (Q : GlobalKGroup F) (S : Finset (Place F)) :=
  Σ i, ConjClasses (Q.ComponentPoints S i)

/-- Localization on the disjoint union of rational semisimple classes. -/
def localize (Q : GlobalKGroup F) (S : Finset (Place F)) (c : RationalClasses Q.toMultipleGroup) :
    LocalComponentClasses Q S :=
  ⟨Q.indices S c.1, localizeClass Q S c.1 c.2⟩

variable (q : GlobalCentralExtension G Q) {S : Finset (Place F)}

/-- Conjugacy class of the image in the quotient of a local lift. -/
def projectClass (p : G.Points S) : LocalComponentClasses Q S :=
  ⟨q.indicesAt S p.1, ConjClasses.mk (q.pointsAt S p.1 p.2)⟩

theorem projectClass_of_mem_orbit
    {H : ∀ j : G.Indices S, Subgroup (G.ComponentPoints S j)}
    {j : G.Indices S} {x : G.ComponentPoints S j} {p : G.Points S}
    (hp : p ∈ q.globalKernel.orbit H j x) :
    projectClass q p = projectClass q ⟨j, x⟩ := by
  obtain ⟨z, h, rfl⟩ := hp
  apply congrArg (Sigma.mk (q.indicesAt S j))
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  apply IsConj.symm
  refine isConj_iff.mpr ⟨q.pointsAt S j h.val, ?_⟩
  rw [map_mul, q.pointsAt_embedAt, one_mul, MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- For unrestricted conjugators the whole preimage is one orbit. -/
theorem projectClass_eq_iff_mem_orbit (p : G.Points S) (j : G.Indices S)
    (x : G.ComponentPoints S j) :
    projectClass q p = projectClass q ⟨j, x⟩ ↔
      p ∈ q.globalKernel.orbit (fun _ => ⊤) j x := by
  refine ⟨?_, projectClass_of_mem_orbit q⟩
  rintro he
  obtain ⟨k, y⟩ := p
  have hkj : k = j := q.indicesAt_injective S (congrArg Sigma.fst he)
  subst k
  have hc : ConjClasses.mk (q.pointsAt S j y) = ConjClasses.mk (q.pointsAt S j x) :=
    eq_of_heq (Sigma.mk.inj he).2
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hc).symm
  obtain ⟨h, rfl⟩ := q.pointsAt_surjective S j g
  have hz : y * (MulAut.conj h x)⁻¹ ∈ (q.globalKernel.embedAt S j).range := by
    rw [← q.pointsAt_ker, MonoidHom.mem_ker, map_mul, map_inv, MulAut.conj_apply, map_mul,
      map_mul, map_inv, hg, mul_inv_cancel]
  obtain ⟨z, hz⟩ := hz
  refine ⟨z, ⟨h, Subgroup.mem_top _⟩, ?_⟩
  rw [hz, inv_mul_cancel_right]

variable {ζ : q.globalKernel.Character}

theorem exists_quotientClass (c : ζ.SS S) :
    ∃! d : LocalComponentClasses Q S, ∀ p ∈ c.val, projectClass q p = d := by
  obtain ⟨j, x, hx, _⟩ := c.property
  rw [hx]
  refine ⟨projectClass q ⟨j, x.val⟩, fun _ hp => projectClass_of_mem_orbit q hp, ?_⟩
  intro d hd
  symm
  apply hd
  exact ⟨1, 1, by simp⟩

/-- The class in the quotient attached to a semisimple distribution class. -/
def quotientClass (c : ζ.SS S) : LocalComponentClasses Q S :=
  (exists_quotientClass q c).choose

theorem projectClass_eq (c : ζ.SS S) (p : G.Points S) (hp : p ∈ c.val) :
    projectClass q p = quotientClass q c :=
  (exists_quotientClass q c).choose_spec.1 p hp

/-- The outer index in the invariant descent formula (1.4). -/
abbrev RationalFibre (c : ζ.SS S) :=
  {d : RationalClasses Q.toMultipleGroup // localize Q S d = quotientClass q c}

theorem RationalFibre.component (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    {c : ζ.SS S} (d e : RationalFibre q c) : d.val.1 = e.val.1 :=
  Q.oneToOne S hS (congrArg Sigma.fst (d.property.trans e.property.symm))

end Descent
end Langlands.Stabilization.Geometric
