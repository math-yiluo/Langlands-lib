import Langlands.Endoscopy.Global.AuxiliaryDualProjection

/-! # Moving the torus formula for a dual inclusion -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

section Geometry

variable {k : Type} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    {T T' U U' : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G} {j : U.toGrp ⟶ H} {j' : U'.toGrp ⟶ H}
    {q : G ⟶ H} {r : T ⟶ U} {r' : T' ⟶ U'}

private theorem descentHom (hr : i ≫ q = CommGroupScheme.groupHom r ≫ j)
    (hr' : i' ≫ q = CommGroupScheme.groupHom r' ≫ j')
    (s : U ⟶ T) (hs : s ≫ r = 𝟙 U) {g : rationalPoints G} {e : T ≅ T'}
    (he : i ≫ (G.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ i') :
    CommGroupScheme.groupHom (s ≫ e.hom ≫ r') ≫ j' =
      j ≫ (H.innerIso (g ≫ q.hom.hom)).hom := by
  have h : CommGroupScheme.groupHom s ≫ CommGroupScheme.groupHom r = 𝟙 _ := by
    change CommGroupScheme.groupHom (s ≫ r) = _
    rw [hs]
    rfl
  change (CommGroupScheme.groupHom s ≫ CommGroupScheme.groupHom e.hom ≫
    CommGroupScheme.groupHom r') ≫ j' = _
  rw [Category.assoc, Category.assoc, ← hr', ← Category.assoc (CommGroupScheme.groupHom e.hom),
    ← he, Category.assoc i, innerIso_hom_comp, ← Category.assoc i, hr,
    Category.assoc (CommGroupScheme.groupHom r), ← Category.assoc, h, Category.id_comp]

private theorem torus_cancel (hj : IsClosedSubgroup j) {V : CommGroupScheme (Spec (CommRingCat.of k))}
    {a b : V ⟶ U} (h : CommGroupScheme.groupHom a ≫ j = CommGroupScheme.groupHom b ≫ j) :
    a = b := by
  have : IsClosedImmersion j.hom.hom.left := hj
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have hrep : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨inferInstance, rfl⟩
  exact Additive.toMul.injective (hrep.hom_ext h)

private theorem descent_inv (hj : IsClosedSubgroup j) {f : U ⟶ U'} {l : U' ⟶ U}
    {x : rationalPoints H}
    (hf : CommGroupScheme.groupHom f ≫ j' = j ≫ (H.innerIso x).hom)
    (hl : CommGroupScheme.groupHom l ≫ j = j' ≫ (H.innerIso x⁻¹).hom) : f ≫ l = 𝟙 U := by
  apply torus_cancel hj
  change (CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom l) ≫ j = 𝟙 _ ≫ j
  rw [Category.assoc, hl, ← Category.assoc, hf, Category.assoc, innerIso_inv_hom,
    Iso.hom_inv_id, Category.comp_id, Category.id_comp]

private theorem descent (hj : IsClosedSubgroup j) (hj' : IsClosedSubgroup j')
    (hr : i ≫ q = CommGroupScheme.groupHom r ≫ j)
    (hr' : i' ≫ q = CommGroupScheme.groupHom r' ≫ j')
    (s : U ⟶ T) (hs : s ≫ r = 𝟙 U) (s' : U' ⟶ T') (hs' : s' ≫ r' = 𝟙 U')
    {g : rationalPoints G} {e : T ≅ T'}
    (he : i ≫ (G.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ i')
    (he' : i' ≫ (G.innerIso g⁻¹).hom = CommGroupScheme.groupHom e.inv ≫ i) :
    ∃ d : U ≅ U', j ≫ (H.innerIso (g ≫ q.hom.hom)).hom = CommGroupScheme.groupHom d.hom ≫ j' ∧
      e.hom ≫ r' = r ≫ d.hom := by
  have hf := descentHom hr hr' s hs (e := e) he
  have hl := descentHom hr' hr s' hs' (e := e.symm) he'
  rw [GrpObj.inv_comp] at hl
  refine ⟨⟨_, _, descent_inv hj hf hl, descent_inv hj' hl (by rw [inv_inv]; exact hf)⟩,
    hf.symm, ?_⟩
  apply torus_cancel hj'
  change (CommGroupScheme.groupHom e.hom ≫ CommGroupScheme.groupHom r') ≫ j' =
    (CommGroupScheme.groupHom r ≫ CommGroupScheme.groupHom (s ≫ e.hom ≫ r')) ≫ j'
  rw [Category.assoc, ← hr', ← Category.assoc, ← he, Category.assoc, innerIso_hom_comp,
    ← Category.assoc i, hr, Category.assoc, Category.assoc, hf]

end Geometry

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L J : MatrixLGroup (Field.absoluteGaloisGroup F)}
local notation "K" => AlgebraicClosure F
local notation "B" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "C" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- A torus point in the matrix group, with its membership proof. -/
def torusPoint (N : DualModel F G L) (b : Choice F G) (x : TorusDualPoints b) : L.dual :=
  ⟨N.embed b x, (N.isDual b).2.1 ⟨x, rfl⟩⟩

private theorem move_conjugator {H : Type} [Group H] {t v x y : H}
    (h : t * x * t⁻¹ = v * y * v⁻¹) : y = v⁻¹ * t * x * (v⁻¹ * t)⁻¹ := by
  calc
    _ = v⁻¹ * (v * y * v⁻¹) * v := by group
    _ = _ := by rw [← h]; group

variable [NumberField F]

set_option maxHeartbeats 2000000 in
/-- An identity on the dual of one compatible pair of maximal tori gives the
identity up to conjugation on every other compatible pair. -/
theorem move_torus (z : ZExtension G) (M : DualModel F z.H J) (N : DualModel F G L)
    (i : L.dual →* J.dual)
    (a : Choice F z.H) (b : Choice F G) (r : a.torus ⟶ b.torus)
    (hr : a.inclusion ≫ z.p = CommGroupScheme.groupHom r ≫ b.inclusion)
    (hi : ∀ x, i (torusPoint N b x) = torusPoint M a (dualPullback a b ((C).map r) x))
    (a' : Choice F z.H) (b' : Choice F G) (r' : a'.torus ⟶ b'.torus)
    (hr' : a'.inclusion ≫ z.p = CommGroupScheme.groupHom r' ≫ b'.inclusion) :
    ∃ u : J.dual, ∀ x, i (torusPoint N b' x) =
      u * torusPoint M a' (dualPullback a' b' ((C).map r') x) * u⁻¹ := by
  obtain ⟨g, e, he⟩ := Choice.exists_isConjugationComparison K z.isZExtension.source_reductive a a'
  obtain ⟨s, hs⟩ := ZDual.geometric_section z a b r hr
  obtain ⟨s', hs'⟩ := ZDual.geometric_section z a' b' r' hr'
  obtain ⟨d, hd, hcomm⟩ := descent (k := K) (G := (B).obj z.H) (H := (B).obj G)
    (T := (C).obj a.torus) (T' := (C).obj a'.torus) (U := (C).obj b.torus) (U' := (C).obj b'.torus)
    (i := (B).map a.inclusion) (i' := (B).map a'.inclusion) (q := (B).map z.p)
    (j := (B).map b.inclusion) (j' := (B).map b'.inclusion) (g := g) (e := e)
    (r := (C).map r) (r' := (C).map r') (b.geometric_isMaximalTorus K).2.1
    (b'.geometric_isMaximalTorus K).2.1 (ZDual.geometric_square z a b r hr)
    (ZDual.geometric_square z a' b' r' hr') s hs s' hs' he he.symm
  obtain ⟨w, hw, hw'⟩ := (M.compare a a' e).mp ⟨g, he⟩
  obtain ⟨v, hv, hv'⟩ := (N.compare b b' d).mp ⟨g ≫ ((B).map z.p).hom.hom, hd⟩
  let y : L.dual := ⟨v, hv⟩
  let t : J.dual := ⟨w, hw⟩
  refine ⟨(i y)⁻¹ * t, fun x => ?_⟩
  have h₁ : y * torusPoint N b' x * y⁻¹ = torusPoint N b (dualPullback b b' d.hom x) :=
    Subtype.ext (hv' x)
  have h₂ : t * torusPoint M a' (dualPullback a' b' ((C).map r') x) * t⁻¹ =
      torusPoint M a (dualPullback a b ((C).map r) (dualPullback b b' d.hom x)) := by
    trans torusPoint M a (dualPullback a a' e.hom (dualPullback a' b' ((C).map r') x))
    · exact Subtype.ext (hw' _)
    apply congrArg (torusPoint M a)
    refine MonoidHom.ext fun ν => ?_
    change x (ofAdd ((ν.toAdd ≫ e.hom) ≫ (C).map r')) =
      x (ofAdd ((ν.toAdd ≫ (C).map r) ≫ d.hom))
    rw [Category.assoc, hcomm, Category.assoc]
  rw [← hi, ← h₁, map_mul, map_mul, map_inv] at h₂
  exact move_conjugator h₂

end Langlands.Endoscopy.Global.AuxiliaryDualFibre
