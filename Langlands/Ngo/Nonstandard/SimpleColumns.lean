import Langlands.Ngo.Nonstandard.ColumnBiproduct
import Langlands.Ngo.Nonstandard.GenericRows

/-! # Testing the strict local columns on simple sheaves of one support -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ProEtale
open scoped CategoryTheory.Obj ENat ZeroObject

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived restrictionAdditive

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y U : Scheme.{u}}

/-- A complex lies in the perverse heart with no boundary and has
lisse ordinary cohomology after the indicated restriction. -/
def IsLisseExtension (J : Heart ℓ Y ⥤ Heart ℓ U) (D : Db ℓ Y) : Prop :=
  ∃ L : Heart ℓ Y, NoBoundary J L ∧ LisseCohomology ℓ (J.obj L).obj ∧ Nonempty (L.obj ≅ D)

namespace IsLisseExtension
variable {J : Heart ℓ Y ⥤ Heart ℓ U} {D D' : Db ℓ Y}

theorem of_iso (h : IsLisseExtension J D) (e : D ≅ D') : IsLisseExtension J D' := by
  obtain ⟨L, hn, hl, ⟨i⟩⟩ := h
  exact ⟨L, hn, hl, ⟨i ≪≫ e⟩⟩

variable [J.Additive] [HasFiniteBiproducts (Heart ℓ Y)]

private def evaluate (J : Heart ℓ Y ⥤ Heart ℓ U) (m : ℤ) :=
  J ⋙ (heart ℓ U).ι ⋙ ordinary ℓ U m ⋙ (adicSheafEquivCondensedMod ℓ U).inverse

private instance evalAdditive (m : ℤ) : (evaluate J m).Additive := by
  have : ((heart ℓ U).ι ⋙ ordinary ℓ U m).Additive := by
    constructor
    intro A B f g
    exact (ordinary ℓ U m).map_add (f := f.hom) (g := g.hom)
  change (J ⋙ ((heart ℓ U).ι ⋙ ordinary ℓ U m) ⋙ (adicSheafEquivCondensedMod ℓ U).inverse).Additive
  infer_instance

theorem of_zero (hz : IsZero D) : IsLisseExtension J D := by
  have h := isZero_zero (Heart ℓ Y)
  refine ⟨0, fun _ _ => ⟨fun _ => h.eq_of_tgt _ _, fun _ => h.eq_of_src _ _⟩, ?_,
    ⟨((isZero_heart_iff ℓ _).mp h).iso hz⟩⟩
  intro m
  have hl := IsAdicLisseSheaf.of_isZero ((evaluate J m).map_isZero h)
  exact IsLocallyFree.of_iso ((adicSheafEquivCondensedMod ℓ U).counitIso.app _) hl.isLocallyFree

theorem biprod [HasBinaryBiproducts (Db ℓ Y)] (h : IsLisseExtension J D)
    (h' : IsLisseExtension J D') : IsLisseExtension J (D ⊞ D') := by
  obtain ⟨K, hk, hK, ⟨i⟩⟩ := h
  obtain ⟨L, hl, hL, ⟨j⟩⟩ := h'
  have : (heart ℓ Y).ι.Additive := by constructor; intro A B f g; rfl
  have : HasBinaryBiproducts (Heart ℓ Y) := hasBinaryBiproducts_of_finite_biproducts _
  have : PreservesBinaryBiproduct K L (heart ℓ Y).ι :=
    preservesBinaryBiproduct_of_preservesBiproduct _ K L
  refine ⟨K ⊞ L, ?_, ?_, ⟨(heart ℓ Y).ι.mapBiprod K L ≪≫ Limits.biprod.mapIso i j⟩⟩
  · intro Z hz
    constructor
    · intro f
      apply Limits.biprod.hom_ext
      · rw [zero_comp]; exact (hk Z hz).1 _
      · rw [zero_comp]; exact (hl Z hz).1 _
    · intro f
      apply Limits.biprod.hom_ext'
      · rw [comp_zero]; exact (hk Z hz).2 _
      · rw [comp_zero]; exact (hl Z hz).2 _
  · intro m
    have a : IsAdicLisseSheaf ((evaluate J m).obj K) :=
      isAdicLisseSheaf_inverse_obj_of_isLocallyFree (hK m)
    have b : IsAdicLisseSheaf ((evaluate J m).obj L) :=
      isAdicLisseSheaf_inverse_obj_of_isLocallyFree (hL m)
    have : PreservesBinaryBiproduct K L (evaluate J m) :=
      preservesBinaryBiproduct_of_preservesBiproduct _ K L
    have l := (a.biprod b).of_iso ((evaluate J m).mapBiprod K L).symm
    exact IsLocallyFree.of_iso ((adicSheafEquivCondensedMod ℓ U).counitIso.app _) l.isLocallyFree

/-- A split object of finite length can be tested on its simple retracts.
The functor into the derived category need only be additive. -/
theorem of_simples [HasBinaryBiproducts (Db ℓ Y)] {E : Type*} [Category* E] [Abelian E]
    (len : LengthInduction E) (F : E ⥤ Db ℓ Y) [F.Additive] {K : E} (h : SplitSubobjects K)
    (hs : ∀ (T : E) [Simple T], Retract T K → IsLisseExtension J (F.obj T)) :
    IsLisseExtension J (F.obj K) := by
  refine len (fun X => Retract X K → IsLisseExtension J (F.obj X))
    (fun _ hz _ => of_zero (F.map_isZero hz)) (fun T ht => hs T) ?_ ?_ K (Retract.refl K)
  · intro X Y e hx r
    exact (hx ((Retract.ofIso e).trans r)).of_iso (F.mapIso e)
  · intro S ex h₁ h₃ r
    have := ex.mono_f
    have := (h.of_mono r.i) _ S.f inferInstance
    let s := ShortComplex.Splitting.ofExactOfRetraction S ex.exact
      (retraction S.f) (IsSplitMono.id _) ex.epi_g
    let t₁ : Retract S.X₁ S.X₂ := ⟨S.f, s.r, s.f_r⟩
    let t₃ : Retract S.X₃ S.X₂ := ⟨s.s, S.g, s.s_g⟩
    exact ((h₁ (t₁.trans r)).biprod (h₃ (t₃.trans r))).of_iso (s.map F).isoBinaryBiproduct.symm

end IsLisseExtension

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    [TopologicalSpace.NoetherianSpace U] [HasFiniteBiproducts (Heart ℓ Y)]
    {C A : Db ℓ X} {h : HasMiddleCut ℓ X 0} {Z : Set X} {B : ℤ → Heart ℓ X}
    {s : ∀ i, Retract (B i) ((perverseCohomology ℓ X h i).obj C)}
    {a : ∀ i, ((perverseCohomology ℓ X h i).obj C).obj⟦-i⟧ ⟶ C}
    {b : ∀ i, C ⟶ ((perverseCohomology ℓ X h i).obj C).obj⟦-i⟧}
    {g : Y ⟶ X} {n k : ℤ} {t : Y} {F : Type u} [Field F] {d : ℕ}
    [IsLocallyNoetherian U] [CompactSpace U] [IrreducibleSpace U] [IsRegular U]

/-- It suffices to test the normalized pullback on simple constituents
with the given exact support, irrespective of their perverse degree. -/
theorem HasLocalColumns.of_simples (len : LengthInduction (Heart ℓ X))
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A)
    (sum : PerverseSum ℓ C (fun i => (perverseCohomology ℓ X h i).obj C) a b)
    (hs : IsSupportSummand h C Z B s)
    (base : U ⟶ Spec (.of F)) (hd : topologicalKrullDim U = (d : ℕ∞))
    {j : U ⟶ Y} [IsOpenImmersion j] {hj : PreservesHeart ℓ j}
    {I : Heart ℓ U ⥤ Heart ℓ Y} (ext : IsIntermediateExtension (restrictHeart ℓ j hj) I)
    {w : U} (hw : IsGenericPoint w Set.univ) (ht : j w = t)
    (deg : -k + n = -(d : ℤ))
    (test : ∀ (T : Heart ℓ X) [Simple T], closedSupport ℓ T.obj = Z →
      (∃ i, Nonempty (Retract T ((perverseCohomology ℓ X h i).obj C))) →
      IsLisseExtension (restrictHeart ℓ j hj) (((pull ℓ g).obj T.obj)⟦-n⟧)) :
    HasLocalColumns B k g t := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X h).abelianHeartFullSubcategory
  let G := (heart ℓ X).ι ⋙ pull ℓ g ⋙ shiftFunctor (Db ℓ Y) (-n)
  have : (heart ℓ X).ι.Additive := by constructor; intro A B f g; rfl
  have : (pull ℓ g).Additive := by unfold pull; infer_instance
  have : G.Additive := by unfold G; infer_instance
  refine HasLocalColumns.of_summands sum s base hd ext hw ht deg ?_
  intro i
  have split := (splitSubobjects_of_degrees len degrees c i).of_mono (s i).i
  have H : IsLisseExtension (restrictHeart ℓ j hj) (G.obj (B i)) :=
    IsLisseExtension.of_simples len G split fun T _ r =>
      test T ((hs i).of_mono r.i) ⟨i, ⟨r.trans (s i)⟩⟩
  obtain ⟨K, hK, hl, ⟨e⟩⟩ := H
  refine ⟨K, hK, hl, ⟨(shiftFunctor (Db ℓ Y) (n - i)).mapIso e ≪≫ ?_⟩⟩
  exact ((shiftFunctorAdd' (Db ℓ Y) (-n) (n - i) (-i) (by omega)).app _).symm ≪≫
    ((pull ℓ g).commShiftIso (-i)).symm.app (B i).obj

end Langlands.Ngo.Nonstandard
