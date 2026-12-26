import Langlands.Stabilization.Geometric.OrbitalNormalizations
import Langlands.Stabilization.Geometric.UnipotentOrbitalFiniteness
import Langlands.Stabilization.Geometric.Descent.UnipotentOrbit
import Langlands.Stabilization.Geometric.Descent.JordanPart
import Langlands.Stabilization.Geometric.Descent.SemisimpleBlocks
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.BaseChange

/-! # Ordinary and regular stable classes for a torus -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Classical

universe u

namespace Langlands.Stabilization.Geometric

section Field

variable {k : Type u} [Field k] [CharZero k] {C : Component k}

theorem Component.torus_commute (ht : IsTorus C.G) {U : Over (Spec (CommRingCat.of k))}
    (x y : U ⟶ C.G.X) : Commute x y := by
  obtain ⟨⟨h⟩⟩ := (isCommMonObj_iff_isMulCommutative _).mp ht.isCommMonObj U
  exact h x y

set_option backward.isDefEq.respectTransparency false in
theorem Component.stronglyRegular_of_torus (ht : IsTorus C.G) (x : C.points) :
    C.StronglyRegular x := by
  constructor
  · intro n ρ
    rw [JordanComponents.rationalMatrix_eq_affineMatrix]
    let := C.reductive.isAffineHom
    let := isAffine_of_isAffineHom C.G.X.hom
    let f : CommAlgCat.of k k ⟶ CommAlgCat.of k (AlgebraicClosure k) :=
      CommAlgCat.ofHom (Algebra.ofId _ _)
    have h := SemisimplePoints.isSemisimple_of_isMultiplicativeType C.G
      ht.isMultiplicativeType ρ ((algSpec _).map f.op ≫ rationalPointEquiv k C.G.X x)
    rw [MatrixRepresentation.affineMatrix_naturality] at h
    exact h
  · have h : C.G.pointCentralizer x = ⊤ := by
      apply le_antisymm
      · exact fun _ _ _ => trivial
      intro U y _
      rw [mem_pointCentralizer]
      exact (Component.torus_commute ht _ _).eq
    have hid : (C.G.pointCentralizer x).IsRepresentedBy (𝟙 C.G) := by
      rw [h]
      exact SubgroupFunctor.top_isRepresentedBy_id _
    exact IsTorus.of_iso
      ((Descent.fullCentralizer C.reductive x).represents.isoOfIsRepresentedBy hid) ht

theorem Component.eq_of_isConj_torus (ht : IsTorus C.G)
    {U : Over (Spec (CommRingCat.of k))} {x y : U ⟶ C.G.X} (h : IsConj x y) : x = y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  rw [(Component.torus_commute ht g x).eq, mul_inv_cancel_right]

theorem MultipleGroup.GeometricallyConjugate.eq_of_torus {M : MultipleGroup k} {i : M.Index}
    {x y : (M.component i).points} (h : M.GeometricallyConjugate (i := i) (j := i) x y)
    (ht : IsTorus (M.component i).G) : x = y := by
  let a : barSpec k ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) := Over.homMk (barSpec k).hom
  have hfpqc := fieldExtension_fpqc k (AlgebraicClosure k)
  have : Surjective (algebraBaseMap k (AlgebraicClosure k)) := hfpqc.1
  have : Flat (algebraBaseMap k (AlgebraicClosure k)) := hfpqc.2.1
  have : Epi a.left := Flat.epi_of_flat_of_surjective (algebraBaseMap k (AlgebraicClosure k))
  have : Epi a := Over.epi_of_epi_left _
  obtain ⟨f, hf, _⟩ := M.isClass
  refine (cancel_epi a).mp ((Component.eq_of_isConj_torus ht (h f hf)).trans ?_)
  exact ((f.ψ i i).toFun (𝟙 _)).injective (f.comp i i i (𝟙 _) (a ≫ y)).symm

end Field

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {i : G.Index} (ht : IsTorus (G.component i).G) (hG : Subsingleton G.Index)

include ht hG

theorem GlobalKGroup.localTorus_of_torus (j : G.Indices V) (v : V) :
    IsTorus ((G.localGroup v.val).component (j v)).G := by
  obtain ⟨l, rfl⟩ := G.onto V j
  rw [hG.elim l i]
  exact IsTorus.of_iso ((G.localization v.val).component i).iso.symm
    (ht.baseChange (K := AtPlace F v.val))

theorem GlobalKGroup.commute_of_torus {j : G.Indices V} (x y : G.ComponentPoints V j) :
    Commute x y := by
  show x * y = y * x
  funext v
  exact (Component.torus_commute (GlobalKGroup.localTorus_of_torus ht hG j v) (x v) (y v)).eq

theorem GlobalCentralTorus.regular_of_torus (Z : GlobalCentralTorus G) (p : G.Points V) :
    Z.RegularModTorus p := by
  intro v
  have hl := GlobalKGroup.localTorus_of_torus ht hG p.1 v
  refine ⟨Component.stronglyRegular_of_torus hl _, ?_⟩
  intro a t h
  let f := (Z.localTorus v.val).embed (p.1 v)
  let : Mono f.hom.hom := IsClosedSubgroup.mono_overHom ((Z.localTorus v.val).closed _)
  have he := Component.eq_of_isConj_torus hl h
  apply (cancel_mono f.hom.hom).mp
  rw [MonObj.one_comp]
  exact mul_right_cancel (he.symm.trans (one_mul _).symm)

theorem GlobalCentralTorus.stableRelated_iff_orbit_of_torus (Z : GlobalCentralTorus G)
    (x y : G.Points V) :
    Z.StableRelated x y ↔ x ∈ Z.orbit (Z.domain V) y.1 y.2 := by
  obtain ⟨j, x⟩ := x
  obtain ⟨l, y⟩ := y
  have hj : j = l := by
    obtain ⟨a, rfl⟩ := G.onto V j
    obtain ⟨b, rfl⟩ := G.onto V l
    rw [hG.elim a b]
  subst l
  constructor
  · intro h
    choose t he using h
    have hx : x = Z.embedAt V j t * y := funext fun v =>
      (he v).eq_of_torus (GlobalKGroup.localTorus_of_torus ht hG j v)
    refine ⟨t, 1, ?_⟩
    simp [hx]
  · rintro ⟨z, g, hg⟩ v
    have he : MulAut.conj g.val y = y := by
      rw [MulAut.conj_apply, (GlobalKGroup.commute_of_torus ht hG g.val y).eq,
        mul_inv_cancel_right]
    have hx : x = Z.embedAt V j z * y := by
      rw [he] at hg
      exact (Sigma.mk.inj hg).2.eq
    subst x
    exact ⟨z v, MultipleGroup.GeometricallyConjugate.refl _⟩

namespace GlobalCentralTorus.Character

/-- The ordinary class of an arbitrary point of the height domain. -/
def orbitalOfTorus (ζ : Z.Character) {j : G.Indices V} (x : Z.domain V j) :
    ζ.OrbitalClass V := by
  have hs (v : V) : ((G.localGroup v.val).component (j v)).Semisimple (x.val v) :=
    (Component.stronglyRegular_of_torus (GlobalKGroup.localTorus_of_torus ht hG j v) _).1
  have hz : Z.orbit (Z.domain V) j x.val ∈ ζ.semisimpleClasses (Z.domain V) := by
    refine ⟨j, x, rfl, hs, ?_⟩
    rintro z ⟨g, hg⟩
    rw [MulAut.conj_apply, (GlobalKGroup.commute_of_torus ht hG g.val x.val).eq,
      mul_inv_cancel_right] at hg
    have he : z = 1 := Z.embedAt_injective V j (by
      rw [map_one]
      exact mul_right_cancel (hg.trans (one_mul _).symm))
    rw [he, map_one]
  refine ⟨_, ⟨_, hz⟩, j, x, x, rfl, rfl, fun v => ⟨hs v, 1, ?_, Commute.one_right _, (mul_one _).symm⟩⟩
  intro n ρ
  rw [map_one, Units.val_one, sub_self]
  exact ⟨1, pow_one _⟩

theorem eq_of_stableRelated {c d : ζ.OrbitalClass V} {x y : G.Points V}
    (hx : x ∈ c.val) (hy : y ∈ d.val) (he : Z.StableRelated x y) : c = d := by
  have hm := (Z.stableRelated_iff_orbit_of_torus ht hG x y).mp he
  rw [Z.orbit_eq_of_point hy] at hm
  exact Subtype.ext ((Z.orbit_eq_of_point hx).symm.trans (Z.orbit_eq_of_point hm))

/-- The stable class on a torus consists of the one ordinary orbit, with
its full inverse image under the central quotient. -/
def stableOfTorus (c : ζ.OrbitalClass V) : ζ.RegularStableClass V where
  orbits := {c}
  nonempty := Finset.singleton_nonempty _
  regular _ _ p _ := Z.regular_of_torus ht hG p
  related := by
    intro d hd x hx e he y hy
    obtain rfl := Finset.mem_singleton.mp hd
    obtain rfl := Finset.mem_singleton.mp he
    rw [Z.stableRelated_iff_orbit_of_torus ht hG, Z.orbit_eq_of_point hy]
    exact hx
  complete := by
    intro d hd x hx e y hy h
    rw [← eq_of_stableRelated ht hG hx hy h]
    exact hd

theorem RegularStableClass.orbits_eq_singleton (δ : ζ.RegularStableClass V)
    {c : ζ.OrbitalClass V} (hc : c ∈ δ.orbits) : δ.orbits = {c} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨hc, fun d hd => ?_⟩
  obtain ⟨_, j, x, _, hx, _⟩ := c.property
  obtain ⟨_, l, y, _, hy, _⟩ := d.property
  have hx' : (⟨j, x.val⟩ : G.Points V) ∈ c.val := hx.symm ▸ Z.mem_orbit _ _ _
  have hy' : (⟨l, y.val⟩ : G.Points V) ∈ d.val := hy.symm ▸ Z.mem_orbit _ _ _
  exact eq_of_stableRelated ht hG hy' hx' (δ.related d hd _ hy' c hc _ hx')

end GlobalCentralTorus.Character

end Langlands.Stabilization.Geometric
