import Langlands.Ngo.Nonstandard.GenericCapPull
import Langlands.Ngo.Nonstandard.ColumnStratum

/-! # Stratum tests with derived restriction on a local scheme -/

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

/-- A perverse object up to isomorphism, with no maps to or from perverse
objects whose derived restriction vanishes. -/
def IsCleanColumn (J : Heart ℓ Y ⥤ Db ℓ U) (D : Db ℓ Y) : Prop :=
  ∃ L : Heart ℓ Y, NoBoundary J L ∧ Nonempty (L.obj ≅ D)

namespace IsCleanColumn
variable {J : Heart ℓ Y ⥤ Db ℓ U} {D D' : Db ℓ Y}

theorem of_iso (h : IsCleanColumn J D) (e : D ≅ D') : IsCleanColumn J D' := by
  obtain ⟨L, hn, ⟨i⟩⟩ := h
  exact ⟨L, hn, ⟨i ≪≫ e⟩⟩

variable [HasFiniteBiproducts (Heart ℓ Y)]

theorem of_zero (hz : IsZero D) : IsCleanColumn J D := by
  have h := isZero_zero (Heart ℓ Y)
  exact ⟨0, fun _ _ => ⟨fun _ => h.eq_of_tgt _ _, fun _ => h.eq_of_src _ _⟩,
    ⟨((isZero_heart_iff ℓ _).mp h).iso hz⟩⟩

theorem biprod [HasBinaryBiproducts (Db ℓ Y)] (h : IsCleanColumn J D)
    (h' : IsCleanColumn J D') : IsCleanColumn J (D ⊞ D') := by
  obtain ⟨K, hk, ⟨i⟩⟩ := h
  obtain ⟨L, hl, ⟨j⟩⟩ := h'
  have : (heart ℓ Y).ι.Additive := by constructor; intro A B f g; rfl
  have : HasBinaryBiproducts (Heart ℓ Y) := hasBinaryBiproducts_of_finite_biproducts _
  have : PreservesBinaryBiproduct K L (heart ℓ Y).ι :=
    preservesBinaryBiproduct_of_preservesBiproduct _ K L
  refine ⟨K ⊞ L, ?_, ⟨(heart ℓ Y).ι.mapBiprod K L ≪≫ Limits.biprod.mapIso i j⟩⟩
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

/-- A split object of finite length can be tested on its simple retracts.
The functor into the derived category need only be additive. -/
theorem of_simples [HasBinaryBiproducts (Db ℓ Y)] {E : Type*} [Category* E] [Abelian E]
    (len : LengthInduction E) (F : E ⥤ Db ℓ Y) [F.Additive] {K : E} (h : SplitSubobjects K)
    (hs : ∀ (T : E) [Simple T], Retract T K → IsCleanColumn J (F.obj T)) :
    IsCleanColumn J (F.obj K) := by
  refine len (fun X => Retract X K → IsCleanColumn J (F.obj X))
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

end IsCleanColumn

/-- Take lissity on the open in the ordinary derived category. -/
theorem lisseDerivedColumns_biproduct {ι : Type} [Finite ι] (K : ι → Heart ℓ Y) [HasBiproduct K]
    (J : Heart ℓ Y ⥤ Db ℓ U) [J.Additive] (h : ∀ i, LisseCohomology ℓ (J.obj (K i))) :
    LisseCohomology ℓ (J.obj (⨁ K)) := by
  intro m
  let E := adicSheafEquivCondensedMod ℓ U
  let F := J ⋙ ordinary ℓ U m ⋙ E.inverse
  have : F.Additive := by unfold F; infer_instance
  have l (i) : IsAdicLisseSheaf (F.obj (K i)) :=
    isAdicLisseSheaf_inverse_obj_of_isLocallyFree (h i m)
  have hl := (IsAdicLisseSheaf.biproduct l).of_iso (F.mapBiproduct K).symm
  exact IsLocallyFree.of_iso (E.counitIso.app _) hl.isLocallyFree

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    [TopologicalSpace.NoetherianSpace U] [HasFiniteBiproducts (Heart ℓ Y)]
    {C A : Db ℓ X} {h : HasMiddleCut ℓ X 0} {Z : Set X} {B : ℤ → Heart ℓ X}
    {s : ∀ i, Retract (B i) ((perverseCohomology ℓ X h i).obj C)}
    {a : ∀ i, ((perverseCohomology ℓ X h i).obj C).obj⟦-i⟧ ⟶ C}
    {b : ∀ i, C ⟶ ((perverseCohomology ℓ X h i).obj C).obj⟦-i⟧}
    {g : Y ⟶ X} {n k : ℤ} {t : Y} {d : ℕ}
    {V : Scheme.{u}}

/-- Test perversity and boundary on simple retracts of the ambient perverse
cohomology. Use the common lisse stratum of the total complex for the
endomorphism test on the sum. -/
theorem HasGenericColumns.of_stratum (len : LengthInduction (Heart ℓ X))
    (degrees : SplitPerverseDegrees ℓ h A) (c : Retract C A)
    (sum : PerverseSum ℓ C (fun i => (perverseCohomology ℓ X h i).obj C) a b)
    (hs : IsSupportSummand h C Z B s)
    (hd : topologicalKrullDim (closure ({t} : Set Y)) = (d : ℕ∞)) (deg : -k + n = -(d : ℤ))
    {j : U ⟶ Y} {i : V ⟶ X} {f : U ⟶ V} (sq : j ≫ g = f ≫ i)
    (hl : LisseCohomology ℓ ((pull ℓ i).obj C))
    (full : ∀ R : Heart ℓ Y, NoBoundary ((heart ℓ Y).ι ⋙ pull ℓ j) R →
      LisseCohomology ℓ ((pull ℓ j).obj R.obj) → HasGenericEndomorphisms R t (-(d : ℤ)))
    (test : ∀ (T : Heart ℓ X) [Simple T], closedSupport ℓ T.obj = Z →
      (∃ i, Nonempty (Retract T ((perverseCohomology ℓ X h i).obj C))) →
      IsCleanColumn ((heart ℓ Y).ι ⋙ pull ℓ j) (((pull ℓ g).obj T.obj)⟦-n⟧)) :
    HasGenericColumns B k g t := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X h).abelianHeartFullSubcategory
  let G := (heart ℓ X).ι ⋙ pull ℓ g ⋙ shiftFunctor (Db ℓ Y) (-n)
  have : (heart ℓ X).ι.Additive := by constructor; intro A B f g; rfl
  have : (pull ℓ g).Additive := by unfold pull; infer_instance
  have : G.Additive := by unfold G; infer_instance
  have : (heart ℓ Y).ι.Additive := by constructor; intro A B f g; rfl
  have : (pull ℓ j).Additive := by unfold pull; infer_instance
  let J := (heart ℓ Y).ι ⋙ pull ℓ j
  have clean (l : ℤ) : IsCleanColumn J (G.obj (B l)) := by
    have split := (splitSubobjects_of_degrees len degrees c l).of_mono (s l).i
    exact IsCleanColumn.of_simples len G split fun T _ r =>
      test T ((hs l).of_mono r.i) ⟨l, ⟨r.trans (s l)⟩⟩
  unfold IsCleanColumn at clean
  choose K noB cmp using clean
  let δ (l : ℤ) : (K l).obj⟦n - l⟧ ≅ (pull ℓ g).obj ((B l).obj⟦-l⟧) :=
    (shiftFunctor (Db ℓ Y) (n - l)).mapIso (cmp l).some ≪≫
      ((shiftFunctorAdd' (Db ℓ Y) (-n) (n - l) (-l) (by omega)).app _).symm ≪≫
      ((pull ℓ g).commShiftIso (-l)).symm.app (B l).obj
  obtain ⟨S, zero⟩ := finite_localColumns sum s δ
  let L := fun l : S => K l.val
  refine ⟨d, n, hd, deg, ⨁ L, K, columnRetract K S zero, IsColumnSum.of_biproduct K S zero,
    ?_, fun l => ⟨δ l⟩⟩
  rw [deg]
  refine full _ (noBoundary_biproduct J L (fun l => noB l.val)) ?_
  refine lisseDerivedColumns_biproduct L J ?_
  intro l
  let r : Retract ((K l.val).obj⟦n - l.val⟧) ((pull ℓ g).obj C) :=
    (Retract.ofIso (δ l.val)).trans ((((s l.val).map ((heart ℓ X).ι ⋙
      shiftFunctor (Db ℓ X) (-l.val))).trans ⟨a l.val, b l.val, sum.1 l.val⟩).map (pull ℓ g))
  exact columnLisse_summand (pull ℓ j) r (columnLisse_square sq hl)

end Langlands.Ngo.Nonstandard
