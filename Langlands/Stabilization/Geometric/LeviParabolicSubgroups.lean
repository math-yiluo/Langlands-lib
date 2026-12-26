import Langlands.Stabilization.Geometric.UnipotentRadicalCoordinates
import Langlands.GroupScheme.Rational.LeviRetraction

/-! # The parabolic decomposition in the height subgroup -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Aubert.General Topology
open scoped CategoryTheory.MonObj Classical Pointwise

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.GlobalLeviEmbedding

private theorem decomposition_of_retraction {G P L U : Type u}
    [Group G] [Group P] [Group L] [Group U] (H : Subgroup G)
    (p : P →* G) (l : L →* P) (j : U →* P) (q : P →* L)
    (hp : Function.Injective p) (hl : ∀ a, q (l a) = a)
    (hk : ∀ a, q a = 1 ↔ ∃ b, j b = a) (hu : ∀ b, p (j b) ∈ H) :
    IsSemidirectDecomposition (p.range.subgroupOf H) ((p.comp l).range.subgroupOf H)
      ((p.comp j).range.subgroupOf H) := by
  let P' := p.range.subgroupOf H
  let M' := (p.comp l).range.subgroupOf H
  let U' := (p.comp j).range.subgroupOf H
  have hM : M' ≤ P' := by
    rintro a ⟨b,hb⟩; exact ⟨l b,hb⟩
  have hU : U' ≤ P' := by
    rintro a ⟨b,hb⟩; exact ⟨j b,hb⟩
  have hj (b : U) : q (j b) = 1 := (hk _).mpr ⟨b,rfl⟩
  refine ⟨hM,hU,Subgroup.le_normalizer_iff.mpr ?_,
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · rintro g ⟨a,ha⟩ u ⟨b,hb⟩
    obtain ⟨c,hc⟩ := (hk (a * j b * a⁻¹)).mp (by rw [map_mul, map_mul, hj, mul_one,
      map_inv, mul_inv_cancel])
    refine ⟨c,?_⟩
    change p (j c) = g.val * u.val * g.val⁻¹
    change p (j b) = u.val at hb
    rw [hc, map_mul, map_mul, map_inv, ha, hb]
    rfl
  · rw [Subgroup.disjoint_def]
    rintro a ⟨x,hx⟩ ⟨y,hy⟩
    have he : l x = j y := hp (hx.trans hy.symm)
    have hx1 : x = 1 := by rw [← hl x, he, hj]
    apply Subtype.ext
    apply Subtype.ext
    exact hx.symm.trans (by rw [hx1, map_one]; rfl)
  · apply Set.eq_univ_iff_forall.mpr
    intro a
    obtain ⟨x,hx⟩ := a.property
    obtain ⟨y,hy⟩ := (hk ((l (q x))⁻¹ * x)).mp (by rw [map_mul, map_inv, hl, inv_mul_cancel])
    have hxy : p (l (q x)) * p (j y) = a.val.val := by
      rw [← map_mul, hy, mul_inv_cancel_left, hx]
      rfl
    let b : H := ⟨p (j y),hu y⟩
    let c : H := ⟨p (l (q x)), by
      rw [eq_mul_inv_iff_mul_eq.mpr hxy]
      exact H.mul_mem a.val.property (H.inv_mem b.property)⟩
    have hb : b ∈ U' := ⟨y,rfl⟩
    have hc : c ∈ M' := ⟨q x,rfl⟩
    exact ⟨⟨c,hM hc⟩,hc,⟨b,hU hb⟩,hb,Subtype.ext (Subtype.ext hxy)⟩

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {m : GlobalLeviEmbedding M G} {i : M.Index}

/-- A rational parabolic giving the specified Levi and a geometric
unipotent radical for which multiplication is an isomorphism. -/
structure RationalParabolic (m : GlobalLeviEmbedding M G) (i : M.Index) where
  P : GroupScheme (Spec (CommRingCat.of F))
  U : GroupScheme (Spec (CommRingCat.of F))
  p : P ⟶ (G.component (m.index i)).G
  l : (M.component i).G ⟶ P
  j : U ⟶ P
  parabolic : IsParabolicSubgroup p
  levi : IsRationalLeviSubgroup l
  comp : l ≫ p = m.map i
  radical : LeviSubgroup.IsGeometricUnipotentRadical j
  [product : IsIso (subgroupMultiplication l j)]

namespace RationalParabolic

attribute [local instance] product Component.pointTopology GeometricTests.partTopology

theorem nonempty (m : GlobalLeviEmbedding M G) (i : M.Index) : Nonempty (m.RationalParabolic i) := by
  obtain ⟨P,p,l,hp,hl,he⟩ := m.levi i
  obtain ⟨U,j,hj,h⟩ := hl.exists_unipotentRadical
  let _ := h
  exact ⟨⟨P,U,p,l,j,hp,hl,he,hj⟩⟩

variable (R : m.RationalParabolic i) (Z : GlobalCentralTorus G) (V : Finset (Place F))

abbrev Points (X : GroupScheme (Spec (CommRingCat.of F))) :=
  ∀ v : V, X.affinePoints (CommAlgCat.of F (AtPlace F v.val))

/-- Map the product of coefficient points by a rational homomorphism. -/
def atPlaces {X Y : GroupScheme (Spec (CommRingCat.of F))} (f : X ⟶ Y) : Points V X →* Points V Y :=
  MonoidHom.pi fun v : V => (X.affinePointsTarget f (CommAlgCat.of F (AtPlace F v.val))).comp
    (Pi.evalMonoidHom _ v)

theorem coefficient_comp {X : GroupScheme (Spec (CommRingCat.of F))} (f : X ⟶ R.P) :
    G.coefficientHom V (m.index i) (f ≫ R.p) =
      (G.coefficientHom V (m.index i) R.p).comp (atPlaces V f) := by
  refine MonoidHom.ext fun a => funext fun v => ?_
  simp only [GlobalKGroup.coefficientHom, GlobalKGroup.coefficientImage, atPlaces,
    MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply, MonoidHom.pi_apply,
    Pi.evalMonoidHom_apply, affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

abbrev height (i : M.Index) (Z : GlobalCentralTorus G) (V : Finset (Place F))
    {m : GlobalLeviEmbedding M G} := Z.domain V (G.indices V (m.index i))

/-- The intersection of the parabolic with the height domain. -/
def parabolicGroup : Subgroup (height (m := m) i Z V) :=
  (G.coefficientHom V (m.index i) R.p).range.subgroupOf _

/-- The Levi in the same coordinates. -/
def leviGroup (m : GlobalLeviEmbedding M G) (i : M.Index) (Z : GlobalCentralTorus G)
    (V : Finset (Place F)) : Subgroup (height (m := m) i Z V) :=
  (G.coefficientHom V (m.index i) (m.map i)).range.subgroupOf _

/-- The radical in the same coordinates. -/
def radicalGroup : Subgroup (height (m := m) i Z V) :=
  (G.coefficientHom V (m.index i) (R.j ≫ R.p)).range.subgroupOf _

include R in
theorem radical_mem (h : UnipotentRadicalCellsStatement.{u})
    (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) (a : Points V R.U) :
    G.coefficientHom V (m.index i) (R.j ≫ R.p) a ∈ Z.domain V (G.indices V (m.index i)) := by
  have hu : (M.component i).Unipotent 1 := by
    intro n ρ
    rw [map_one, Matrix.GeneralLinearGroup.coe_one, sub_self]
    exact ⟨1,pow_one _⟩
  have ha := ((h m V Z i 1 hv hu R.P R.U R.p R.l R.j R.parabolic R.levi R.comp R.radical).1 a).1
  simp only [map_one, one_mul] at ha
  exact ha

theorem closed_parabolic :
    letI (v : ↥V) : TopologicalSpace (R.P.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
      R.P.affinePointsTopologicalSpace _
    IsClosedEmbedding (G.coefficientHom V (m.index i) R.p) := by
  have : IsAffineHom R.P.X.hom := R.levi.isAffineHom
  have : IsAffine R.P.X.left := isAffine_of_isAffineHom R.P.X.hom
  have : IsClosedImmersion R.p.hom.hom.left := R.parabolic.isClosedSubgroup
  exact G.closed_coefficientHom V _ _

theorem semidirect (h : UnipotentRadicalCellsStatement.{u})
    (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) :
    IsSemidirectDecomposition (R.parabolicGroup Z V) (leviGroup m i Z V) (R.radicalGroup Z V) := by
  let q := leviRetraction R.l R.j R.radical.1.isNormal
  have hl (a : Points V (M.component i).G) : atPlaces V q (atPlaces V R.l a) = a := by
    funext v
    change (a v ≫ R.l.hom.hom) ≫ q.hom.hom = a v
    rw [Category.assoc, ← Grp.comp_hom_hom, show R.l ≫ q = 𝟙 _ from levi_comp_leviRetraction _ _ _,
      Grp.id_hom_hom, Category.comp_id]
  have hk (a : Points V R.P) : atPlaces V q a = 1 ↔ ∃ b, atPlaces V R.j b = a := by
    constructor
    · intro he
      have hex (v : V) : ∃ y, y ≫ R.j.hom.hom = a v :=
        (comp_leviRetraction_eq_one_iff R.l R.j R.radical.1.isNormal (a v)).mp (congrFun he v)
      choose b hb using hex
      exact ⟨b,funext hb⟩
    · rintro ⟨b,rfl⟩
      funext v
      exact (comp_leviRetraction_eq_one_iff R.l R.j R.radical.1.isNormal _).mpr ⟨b v,rfl⟩
  unfold parabolicGroup leviGroup radicalGroup
  rw [← R.comp, R.coefficient_comp V, R.coefficient_comp V]
  let (v : ↥V) : TopologicalSpace (R.P.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
    R.P.affinePointsTopologicalSpace _
  refine decomposition_of_retraction _ _ _ _ _ (R.closed_parabolic V).injective hl hk ?_
  intro b
  have hb := R.radical_mem Z V h hv b
  rw [R.coefficient_comp V] at hb
  exact hb

end RationalParabolic
end Langlands.Stabilization.Geometric.GlobalLeviEmbedding
