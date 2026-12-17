import Langlands.Ngo.Hitchin.MarkedSplitCameral
import Langlands.Ngo.ToralTwistWeyl

/-! # Deck sections from the torsor of outer frames -/

noncomputable section
universe u v w z

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo

variable {S : Scheme.{u}} {D : Type v} [Group D] {R : Over S} {ρ : EtaleRightTorsor S D}
  (s : ρ.F.obj (op R)) (hs : ∀ Z : Over S, Function.Bijective fun f : Z ⟶ R => ρ.F.map f.op s)

namespace EtaleRightTorsor

/-- Right translation of the universal frame by the inverse element. -/
private def translate (d : D) : R ⟶ R :=
  ((hs R).surjective (ρ.act s (LocallyConstant.const R.left d⁻¹))).choose

private theorem translate_frame (d : D) :
    ρ.F.map (translate s hs d).op s = ρ.act s (LocallyConstant.const R.left d⁻¹) :=
  ((hs R).surjective (ρ.act s (LocallyConstant.const R.left d⁻¹))).choose_spec

private theorem translate_one : translate s hs 1 = 𝟙 R := by
  apply (hs R).injective
  change ρ.F.map (translate s hs 1).op s = ρ.F.map (𝟙 (op R)) s
  rw [translate_frame, inv_one, ρ.F.map_id]
  exact ρ.act_one s

private theorem translate_mul (d d' : D) :
    translate s hs (d * d') = translate s hs d' ≫ translate s hs d := by
  apply (hs R).injective
  change ρ.F.map (translate s hs (d * d')).op s =
    ρ.F.map (translate s hs d' ≫ translate s hs d).op s
  rw [translate_frame, op_comp, ρ.F.map_comp, types_comp_apply, translate_frame,
    ρ.restrict_act, translate_frame, ρ.act_mul, mul_inv_rev]
  rfl

/-- A scheme representing a right torsor has a canonical left deck action. -/
def deck : D →* Aut R where
  toFun d := Aut.of {
    hom := translate s hs d
    inv := translate s hs d⁻¹
    hom_inv_id := by rw [← translate_mul, inv_mul_cancel, translate_one]
    inv_hom_id := by rw [← translate_mul, mul_inv_cancel, translate_one] }
  map_one' := Aut.ext (Iso.ext (translate_one s hs))
  map_mul' d d' := Aut.ext (Iso.ext (translate_mul s hs d d'))

theorem deck_frame (d : D) : ρ.F.map (deck s hs d).asIso.hom.op s =
    ρ.act s (LocallyConstant.const R.left d⁻¹) := translate_frame s hs d

include hs in
/-- The deck formula on the universal frame implies simple transitivity on field points. -/
theorem simply_transitive_deck (δ : D →* Aut R)
    (hδ : ∀ d, ρ.F.map (δ d).asIso.hom.op s = ρ.act s (LocallyConstant.const R.left d⁻¹))
    {K : Type u} [Field K] {x : Spec (.of K) ⟶ S} (p q : Over.mk x ⟶ R) :
    ∃! d, q = p ≫ (δ d).asIso.hom := by
  have aux (d : D) : q = p ≫ (δ d).asIso.hom ↔
      ρ.act (ρ.F.map p.op s) (LocallyConstant.const (Over.mk x).left d⁻¹) = ρ.F.map q.op s := by
    rw [eq_comm, ← (hs _).injective.eq_iff]
    dsimp only
    rw [op_comp, ρ.F.map_comp, types_comp_apply, hδ, ρ.restrict_act]
    rfl
  obtain ⟨c, hc, hu⟩ := ρ.simply_transitive (ρ.F.map p.op s) (ρ.F.map q.op s)
  let y := IsLocalRing.closedPoint K
  refine ⟨(c y)⁻¹, (aux _).mpr ?_, fun d hd => ?_⟩
  · rw [inv_inv, show LocallyConstant.const (Over.mk x).left (c y) = c by
        ext z
        exact congrArg c (Subsingleton.elim (α := PrimeSpectrum K) y z)]
    exact hc
  · have he := hu _ ((aux d).mp hd)
    have hv : d⁻¹ = c y := congrArg (fun f => f y) he
    rw [← hv, inv_inv]

end EtaleRightTorsor

private theorem point_bijective {G : Type v} [Finite G]
    {K : Type u} [Field K] (x : Spec (.of K) ⟶ S) :
    Function.Bijective (ConstantFinite.point (Over.mk x) (G := G)) := by
  let j (i : G) : S ⟶ (ConstantFinite.space S G).left := ConstantFinite.sectionHom S i
  have (i : G) : IsOpenImmersion (j i) :=
    inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : G => S) i))
  constructor
  · intro g h he
    have e : x ≫ j g = x ≫ j h := congrArg CommaMorphism.left he
    have e' : j g (x (IsLocalRing.closedPoint K)) = j h (x (IsLocalRing.closedPoint K)) :=
      congrArg (fun f => f (IsLocalRing.closedPoint K)) e
    exact congrArg Sigma.fst ((sigmaι_eq_iff (fun _ : G => S) g h _ _).mp e')
  · intro f
    obtain ⟨i, y, hy⟩ := (sigmaOpenCover (fun _ : G => S)).exists_eq
      (f.left (IsLocalRing.closedPoint K))
    change G at i
    have hm : Set.range f.left ⊆ Set.range (j i) := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum K) z (IsLocalRing.closedPoint K)]
      exact ⟨y, hy⟩
    have he := IsOpenImmersion.lift_fac (j i) f.left hm
    have hx : IsOpenImmersion.lift (j i) f.left hm = x := by
      have e : j i ≫ (ConstantFinite.space S G).hom = 𝟙 S := ConstantFinite.sectionHom_hom i
      have hcomp := congrArg (fun g => g ≫ (ConstantFinite.space S G).hom) he
      rw [Category.assoc, e, Category.comp_id, Over.w] at hcomp
      exact hcomp
    rw [hx] at he
    exact ⟨i, Over.OverMorphism.ext he⟩

attribute [local instance] finite_weylGroup

namespace ToralTwist.Weyl

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M] {I : Type w} {N : Type z}
  [AddCommGroup N] {P : RootDatum I M N} {f : S ⟶ Spec (.of k)}
  {a : D →* P.Aut} [Finite I] {A : ToralTwist f ρ a} (W : A.Weyl)

/-- The Weyl group sections in the universal outer frame. -/
def deckSections : Hitchin.DeckSections R W.group (weylAction a) where
  deck := EtaleRightTorsor.deck s hs
  coord := {
    toFun w := W.chart s (ConstantFinite.point R w)
    map_one' := by rw [ConstantFinite.point_one, map_one]
    map_mul' g h := by rw [← ConstantFinite.point_mul, map_mul] }
  change d w := by
    change _ ≫ W.chart s (ConstantFinite.point R (weylAction a d w)) = W.chart s (ConstantFinite.point R w)
    rw [W.naturality, ConstantFinite.comp_point, EtaleRightTorsor.deck_frame, W.changeFrame,
      map_inv, MulAut.inv_apply_self]

theorem deckSections_frame (d : D) :
    ρ.F.map ((deckSections s hs W).deck d).asIso.hom.op s =
      ρ.act s (LocallyConstant.const R.left d⁻¹) := EtaleRightTorsor.deck_frame s hs d

theorem deckSections_coord (w : P.weylGroup) :
    (deckSections s hs W).coord w = W.chart s (ConstantFinite.point R w) := rfl

include hs in
/-- The compatibility equations alone identify the geometric fibres, independently
of which construction of the sections was used. -/
theorem isSplitting_of_representation (F : Hitchin.DeckSections R W.group (weylAction a))
    (hd : ∀ d, ρ.F.map (F.deck d).asIso.hom.op s = ρ.act s (LocallyConstant.const R.left d⁻¹))
    (hc : ∀ w, F.coord w = W.chart s (ConstantFinite.point R w)) : F.IsSplitting := by
  intro K _ _ x
  refine ⟨EtaleRightTorsor.simply_transitive_deck s hs _ hd, fun p => ?_⟩
  simp only [hc, W.naturality, ConstantFinite.comp_point]
  exact (W.chart (ρ.F.map p.op s)).bijective.comp (point_bijective x)

theorem deckSections_isSplitting : (deckSections s hs W).IsSplitting :=
  isSplitting_of_representation s hs W _ (EtaleRightTorsor.deck_frame s hs)
    (deckSections_coord s hs W)

end ToralTwist.Weyl

end Langlands.Ngo
