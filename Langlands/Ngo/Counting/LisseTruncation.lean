import Langlands.Ngo.Counting.PerverseLisse
import Langlands.Geometry.Perverse.GeometricTruncationProof
import Langlands.Geometry.Perverse.OpenRestrictionProof
import WeilConjectures.CategoryTheory.DerivedCategory.HomotopyColimit
import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.FlatSingle.TopHomology

/-! # Middle truncations of complexes with lisse cohomology -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

universe u

open AlgebraicGeometry ProEtale CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj ZeroObject
open DerivedCategory.TStructure AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Counting
open Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {k : Type u} [Field k]

/-- Ordinary cohomology in its original grading as arithmetic local systems. -/
def ordinaryLisse (K : Db ℓ X) (hl : LisseCohomology ℓ K) (i : ℤ) : ProEtale.LisseSheaf ℓ X :=
  ⟨(ProEtale.adicSheafEquivCondensedMod ℓ X).inverse.obj ((ordinary ℓ X i).obj K),
    isAdicLisseSheaf_inverse_obj_of_isLocallyFree (hl i)⟩

variable [TopologicalSpace.NoetherianSpace X]

/-- Restriction to an open commutes with middle cohomology. -/
theorem perverseCohomology_pull_open {U : Scheme.{u}} [TopologicalSpace.NoetherianSpace U]
    (j : U ⟶ X) [IsOpenImmersion j] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    (h : HasMiddleCut ℓ X 0) (hU : HasMiddleCut ℓ U 0) (K : Db ℓ X) (i : ℤ) :
    Nonempty ((pull ℓ j).obj ((perverseCohomology ℓ X h i).obj K).obj ≅
      ((perverseCohomology ℓ U hU i).obj ((pull ℓ j).obj K)).obj) := by
  let s := middleTStructure ℓ X h
  let r := middleTStructure ℓ U hU
  have hL : ∀ A n, s.IsLE A n → r.IsLE ((pull ℓ j).obj A) n :=
    fun A n hA => ⟨le_pull ℓ j A n hA.le⟩
  have hG : ∀ A n, s.IsGE A n → r.IsGE ((pull ℓ j).obj A) n :=
    fun A n hA => ⟨ge_pull_open ℓ j (openExtensionStable ℓ j) a A n hA.ge⟩
  obtain ⟨e⟩ := compareShiftTrunc s r (pull ℓ j) hL hG i
  exact ⟨e.app K⟩

abbrev ordinaryUpper (K : Db ℓ X) (q : ℤ) : Db ℓ X := ⟨_, (ordinary_truncations ℓ K q).1⟩
abbrev ordinaryLower (K : Db ℓ X) (q : ℤ) : Db ℓ X := ⟨_, (ordinary_truncations ℓ K q).2⟩

private theorem lisseCuts (K : Db ℓ X) (hl : LisseCohomology ℓ K) (q : ℤ) :
    LisseCohomology ℓ (ordinaryUpper K q) ∧ LisseCohomology ℓ (ordinaryLower K q) := by
  let P : ObjectProperty (Modules ℓ X) := ProEtale.IsLocallyFree (coeff ℓ X)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hM ↦ hM.of_iso e⟩
  have : P.ContainsZero := ⟨0, isZero_zero _,
    isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace ℓ X
      (ProEtale.isLocallyFinitelyPresented_of_isZero _ (isZero_zero _))⟩
  have h : DerivedCategory.homologyProperty P K.obj := hl
  exact ⟨DerivedCategory.homologyProperty_truncLE h q, DerivedCategory.homologyProperty_truncGE h q⟩

variable [Finite k] [Fact (ringChar k ≠ ℓ)] [IsAffine X] [IrreducibleSpace X]
    (d : ℕ) (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    [SmoothOfRelativeDimension d a]

include a in
/-- Starting in ordinary degree `n - r` suffices for the middle lower bound
`n` when the cohomology is lisse and `r ≤ d`. -/
theorem ge_of_lisse (n : ℤ) (r : ℕ) (hr : r ≤ d) (K : Db ℓ X) (hl : LisseCohomology ℓ K)
    (hg : K.obj.IsGE (n - r)) : ge ℓ X n K := by
  induction r generalizing K with
  | zero => exact ge_of_ordinary ℓ K n (by simpa using hg)
  | succ r ih =>
    let q := n - (r.succ : ℤ)
    have hq : q + 1 = n - (r : ℤ) := by unfold q; omega
    refine ge_extension ℓ n (ordinaryUpper K q) K (ordinaryLower K (n - r))
      (t.triangleLEGE_distinguished q (n - r) hq K.obj) ?_
      (ih (by omega) _ (lisseCuts K hl (n - r)).2
        (inferInstanceAs (t.IsGE ((t.truncGE (n - r)).obj K.obj) (n - r))))
    have : t.IsGE K.obj q := hg
    have : (ordinaryUpper K q).obj.IsGE q := inferInstanceAs (t.IsGE ((t.truncLE q).obj K.obj) q)
    have : (ordinaryUpper K q).obj.IsLE q := inferInstanceAs (t.IsLE ((t.truncLE q).obj K.obj) q)
    let M := (ordinary ℓ X q).obj (ordinaryUpper K q)
    let e : (ordinaryUpper K q).obj ≅ (DerivedCategory.singleFunctor (Modules ℓ X) q).obj M :=
      DerivedCategory.isoSingleFunctorObjHomologyOfIsGEOfIsLE (ordinaryUpper K q).obj q
    intro A hA f
    have ha := le_shift ℓ X _ q ((d : ℤ) - 1) rfl A
      (le_mono ℓ X (by unfold q; omega : n - 1 ≤ q + ((d : ℤ) - 1)) A hA)
    let i := ((ProEtale.boundedConstructible (coeff ℓ X)).ι.commShiftIso q).app A
    let j := ((DerivedCategory.singleFunctors (Modules ℓ X)).shiftIso q 0 q (by omega)).app M
    apply ObjectProperty.hom_ext
    change f.hom = 0
    rw [← cancel_mono e.hom, zero_comp]
    apply (shiftFunctor _ q).map_eq_zero_iff.mp
    rw [← cancel_epi i.hom, comp_zero]
    apply (cancel_mono j.hom).mp
    rw [zero_comp]
    exact smoothOrthogonality k (.inl inferInstance) ℓ Fact.out X a d M
      ((lisseCuts K hl q).1 q) _ ha _

variable (h : HasMiddleCut ℓ X 0)

include a in
/-- The two sides of an ordinary cut at `n - d` agree with the middle
truncations at `n`. -/
theorem compareLisseCut (K : Db ℓ X) (hl : LisseCohomology ℓ K)
    (n m q b : ℤ) (hn : n + 1 = m) (hq : q = n - d) (hb : b = m - d) :
    Nonempty (((middleTStructure ℓ X h).truncLE n).obj K ≅ ordinaryUpper K q) ∧
    Nonempty (((middleTStructure ℓ X h).truncGE m).obj K ≅ ordinaryLower K b) := by
  let s := middleTStructure ℓ X h
  have h₁ : s.IsLE (ordinaryUpper K q) n := ⟨le_of_ordinary ℓ _ n d
    (topologicalKrullDim_le_of_smoothOfRelativeDimension a d) (by
      rw [← hq]
      exact inferInstanceAs (t.IsLE ((t.truncLE q).obj K.obj) q))⟩
  have h₃ : s.IsGE (ordinaryLower K b) m :=
    ⟨ge_of_lisse d a m d le_rfl _ (lisseCuts K hl b).2 (by
      rw [← hb]
      exact inferInstanceAs (t.IsGE ((t.truncGE b).obj K.obj) b))⟩
  have hqb : q + 1 = b := by omega
  let I := (ProEtale.boundedConstructible (coeff ℓ X)).ι
  let e := I.commShiftIso (1 : ℤ)
  let δ : (ordinaryLower K b).obj ⟶ (ordinaryUpper K q).obj⟦(1 : ℤ)⟧ := (t.truncGEδLE q b hqb).app K.obj
  let f : ordinaryUpper K q ⟶ K := ObjectProperty.homMk ((t.truncLEι q).app K.obj)
  let g : K ⟶ ordinaryLower K b := ObjectProperty.homMk ((t.truncGEπ b).app K.obj)
  let T := Triangle.mk f g (ObjectProperty.homMk (δ ≫ e.inv.app (ordinaryUpper K q)))
  have ht : T ∈ distTriang _ := by
    change Triangle.mk _ _ ((δ ≫ e.inv.app (ordinaryUpper K q)) ≫ e.hom.app (ordinaryUpper K q)) ∈
      distTriang (DerivedCategory (Modules ℓ X))
    rw [Category.assoc, Iso.inv_hom_id_app]
    change Triangle.mk _ _ (δ ≫ 𝟙 ((ordinaryUpper K q).obj⟦(1 : ℤ)⟧)) ∈ distTriang _
    rw [Category.comp_id]
    exact t.triangleLEGE_distinguished q b hqb K.obj
  have : IsIso ((s.truncLE n).map f) := s.isIso₁_truncLE_map_of_isGE T ht n m hn h₃
  have : IsIso ((s.truncGE m).map g) := s.isIso₂_truncGE_map_of_isLE T ht n m hn h₁
  exact ⟨⟨(asIso ((s.truncLE n).map f)).symm ≪≫ asIso ((s.truncLEι n).app _)⟩,
    ⟨asIso ((s.truncGE m).map g) ≪≫ (asIso ((s.truncGEπ m).app _)).symm⟩⟩

private def ordinaryShift (K : Db ℓ X) (i q n : ℤ) (hn : i + q = n) :
    (ordinary ℓ X q).obj (K⟦i⟧) ≅ (ordinary ℓ X n).obj K :=
  (DerivedCategory.homologyFunctor (Modules ℓ X) q).mapIso
    (((ProEtale.boundedConstructible (coeff ℓ X)).ι.commShiftIso i).app K) ≪≫
  ((DerivedCategory.homologyFunctor (Modules ℓ X) 0).shiftIso i q n hn).app K.obj

include a in
/-- The ordinary sheaf in degree `i - d` gives the `i`th middle cohomology
object after placement in degree `-d`. -/
theorem perverseCohomology_lisse (K : Db ℓ X) (hl : LisseCohomology ℓ K) (i : ℤ) :
    Nonempty (((perverseCohomology ℓ X h i).obj K).obj ≅
      shiftedAdic d (ordinaryLisse K hl (i - d))) := by
  let q := -(d : ℤ)
  let B := K⟦i⟧
  have hB : LisseCohomology ℓ B :=
    fun r => (hl (i + r)).of_iso (ordinaryShift K i r _ rfl).symm
  let A := ordinaryUpper B q
  obtain ⟨e⟩ := (compareLisseCut d a h B hB 0 1 q (1 - d) rfl (zero_sub _).symm rfl).1
  obtain ⟨f⟩ := (compareLisseCut d a h A (lisseCuts B hB q).1 (-1) 0 (-1 - d) q
    (by decide) rfl (zero_sub _).symm).2
  let s := middleTStructure ℓ X h
  have : A.obj.IsLE q := inferInstanceAs (t.IsLE ((t.truncLE q).obj B.obj) q)
  have hh := DerivedCategory.isIso_homologyFunctor_map_truncLEι_app (C := Modules ℓ X) q q le_rfl B.obj
  let g : (ordinary ℓ X q).obj A ≅ (ordinary ℓ X (i - d)).obj K :=
    @asIso _ _ _ _ _ hh ≪≫
      ordinaryShift K i q (i - d) (by unfold q; omega)
  let c := (adicSheafEquivCondensedMod ℓ X).counitIso.app ((ordinary ℓ X (i - d)).obj K)
  refine ⟨(s.truncGE 0).mapIso e ≪≫ f ≪≫ ObjectProperty.isoMk _ ?_⟩
  exact DerivedCategory.truncGEIsoSingleFunctorObjHomology A.obj q ≪≫
    (DerivedCategory.singleFunctor _ q).mapIso (g ≪≫ c.symm)

end Langlands.Ngo.Counting
