import Langlands.Endoscopy.SimultaneousTransfer.TowerOverlap
import Langlands.Endoscopy.SimultaneousTransfer.EllipticContainment
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleRestriction

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
universe u w
variable {F : Type u} [Field F] [TopologicalSpace F]

namespace LeviCoordinates
variable {G M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
  {α : G ≅ G} {β : M ≅ M} {δ : N ≅ N}
  (L : LeviCoordinates α β) (W : LeviCoordinates α δ)

/-- A defining cocharacter for the twisted Levi has the given ordinary
Levi as its centralizer and is fixed at the origin of the twisted chart. -/
def Defines (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) : Prop :=
  (Dynamic.centralizer χ).IsRepresentedBy (L.levi ≫ L.incl) ∧
    χ ≫ (adjointAt α L.z).hom = χ

theorem exists_defining : ∃ χ, L.Defines χ := by
  obtain ⟨ψ, hc, he, hp⟩ := L.exists_invariantCocharacter
  refine ⟨_, L.leviRepresents ψ hp, ?_⟩
  rw [Category.assoc, ← L.twist, ← Category.assoc, he]

theorem mem_chart_iff {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (h : L.Defines χ) (y : rationalPoints G) :
    y ∈ Set.range L.chart.j ↔ χ ≫ (adjointAt α y).hom = χ := by
  have hmul : χ ≫ (adjointAt α (y * L.z⁻¹ * L.z)).hom =
      χ ≫ (G.innerIso (y * L.z⁻¹)).hom := by
    rw [adjointAt, Iso.trans_hom, innerIso_mul_hom, ← Category.assoc α.hom, ← Category.assoc]
    exact congrArg (fun f => f ≫ (G.innerIso (y * L.z⁻¹)).hom) h.2
  rw [inv_mul_cancel_right] at hmul
  rw [hmul, ← mem_torusCentralizer_base_iff, torusCentralizer_gm_eq_dynamicCentralizer,
    ← h.1.2, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    rw [L.origin, mul_inv_cancel_right, L.points]
    rfl
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [L.origin, L.points, rationalPoints.map_apply, hx, inv_mul_cancel_right]

/-- Restrict the full regular model to the Levi, given semisimplicity there. -/
theorem regular_of_ambient (y : rationalPoints M) (hs : TwistedSemisimple β y)
    (h : Nonempty (RegularModel α (L.chart.j y))) : Nonempty (RegularModel β y) := by
  obtain ⟨R⟩ := h
  let i := L.levi ≫ L.incl
  have : Mono i.hom.hom := L.leviClosed.mono_overHom
  have rep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance, rfl⟩
  have le : SubgroupFunctor.range R.i ≤ SubgroupFunctor.range i := by
    rw [R.represents.2]
    exact L.fixed_le_levi y ⟨R⟩
  obtain ⟨a, ha⟩ : ∃ a, a ≫ i = R.i := ⟨_, rep.liftOfLE_comp _ le⟩
  have hmono : Mono (a.hom.hom ≫ i.hom.hom) := by
    rw [← Grp.comp_hom_hom, ha]
    exact R.represents.1
  refine ⟨{
    semisimple := hs
    Z := R.Z
    i := a
    commutative := R.commutative
    torus := R.torus
    represents := ⟨mono_of_mono a.hom.hom i.hom.hom, ?_⟩ }⟩
  refine SubgroupFunctor.ext fun T => Subgroup.ext fun x => ?_
  have hx : x ≫ i.hom.hom ∈ (SubgroupFunctor.range R.i).carrier T ↔
      x ∈ (endomorphismFixedSubgroup (adjointAt β y).hom).carrier T := by
    rw [R.represents.2, mem_endomorphismFixedSubgroup, mem_endomorphismFixedSubgroup,
      Category.assoc, ← Grp.comp_hom_hom, ← L.leviSquare, Grp.comp_hom_hom,
      ← Category.assoc, cancel_mono]
  rw [← hx, ← ha, SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  simp only [Grp.comp_hom_hom, ← Category.assoc, cancel_mono]

/-- Setwise containment of one twisted Levi in another after conjugation. -/
def mapsInto (g : rationalPoints G) : Prop :=
  ∀ x, (rationalTwist α).conj g (L.chart.j x) ∈ Set.range W.chart.j

theorem mapsInto_of_elliptic (q : L.regular) (hq : EllipticAt β q.val.val)
    (s : rationalPoints N) (g : rationalPoints G)
    (hg : (rationalTwist α).conj g (L.ambient q).val = W.chart.j s) : L.mapsInto W g := by
  obtain ⟨a, ha⟩ := L.factor_of_elliptic W q hq s g hg
  have hmap (m : rationalPoints M) :
      W.chart.i (rationalPoints.map a m) = g⁻¹ * L.chart.i m * g := by
    rw [W.points, L.points, rationalPoints.map_apply, rationalPoints.map_apply,
      rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, ha, ← innerIso_inv_hom,
      Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self, inv_inv]
  change (rationalTwist α).conj g (L.chart.j q.val.val) = _ at hg
  intro z
  refine ⟨rationalPoints.map a (z * q.val.val⁻¹) * s, ?_⟩
  rw [W.origin, map_mul, mul_assoc, ← W.origin, ← hg, hmap, L.origin, L.origin,
    map_mul, map_inv]
  change _ * (g⁻¹ * _ * _) = g⁻¹ * _ * _
  group

end LeviCoordinates

namespace LocalFamily.LeviTowers
variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F]
  {Z : LocalFamily.{u,w} F} (A : Z.LeviTowers) (p : Z.Proper)

/-- The further Levis represent, up to rational conjugacy, the twisted
centralizers of noncentral cocharacters having a twisted fixed point. -/
def CompleteAt : Prop :=
  ∀ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ (Z.M p).G, ¬ IsCentral χ →
    (∃ y, χ ≫ (adjointAt (Z.M p).α y).hom = χ) →
    ∃ k, ∃ m : rationalPoints (Z.M p).G,
      (A.embedding p k).L.Defines (χ ≫ ((Z.M p).G.innerIso m).inv)

/-- The degree is antitone on twisted Levi inclusions up to conjugacy,
with distinct representatives of the same degree incomparable. -/
def OrderedAt : Prop :=
  ∀ r g, (Z.sourceLevi p).L.mapsInto (Z.sourceLevi r).L g →
    A.degree r ≤ A.degree p ∧ (r ∈ A.reps → A.degree r = A.degree p → r = p)

theorem elliptic_of_interior (ss : LeviSemisimpleDescentStatement.{u})
    (complete : A.CompleteAt p) (q : (Z.sourceLevi p).L.regular) (hq : A.interior p q) :
    EllipticAt (Z.M p).α q.val.val := by
  intro χ hχ
  by_contra hn
  obtain ⟨k, m, hm⟩ := complete χ hn ⟨_, hχ⟩
  let L := (A.embedding p k).L
  let e := (Z.M p).G.innerIso m
  let y := (rationalTwist (Z.M p).α).conj m q.val.val
  have hs : (χ ≫ e.inv) ≫ (adjointAt (Z.M p).α y).hom = χ ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, adjointAt_conj]
    simp only [e, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, hχ]
  obtain ⟨x, hx⟩ := (L.mem_chart_iff hm y).mpr hs
  have hr : Nonempty (RegularModel (Z.M p).α (L.chart.j x)) := by
    rw [hx]
    obtain ⟨R⟩ := q.val.property
    exact ⟨R.transport e (adjointAt_conj _ _ _)⟩
  have hreg := L.regular_of_ambient x (ss _ _ _ _ L x hr) hr
  exact hq k ⟨⟨x, hreg⟩, hr⟩ m hx.symm

theorem separated (ss : LeviSemisimpleDescentStatement.{u})
    (complete : A.CompleteAt p) (ord : A.OrderedAt p) : A.Separated p where
  same q hq s g hg := (Z.sourceLevi p).mem_normalizer_of_elliptic q
    (A.elliptic_of_interior p ss complete q hq) s.val.val g hg
  other q hq r hr s g hg := by
    have h := ord r g ((Z.sourceLevi p).L.mapsInto_of_elliptic (Z.sourceLevi r).L q
      (A.elliptic_of_interior p ss complete q hq) s.val.val g hg)
    rcases hr with lt | ⟨rep, eq, ne⟩
    · exact (not_lt_of_ge h.1) lt
    · exact ne (h.2 rep eq)

end LocalFamily.LeviTowers
end Langlands.Endoscopy.SimultaneousTransfer
