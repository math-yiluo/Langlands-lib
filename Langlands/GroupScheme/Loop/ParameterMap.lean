import Langlands.GroupScheme.Loop.ColengthBaseChange
import Langlands.GroupScheme.Loop
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.Descent.Reindex

/-! # Specializing a group homomorphism over a map of parameter schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Descent

variable {S T U V : Scheme.{u}} {M : GroupScheme S} {N : GroupScheme T}
    (q : T ⟶ S) (m : (baseChange q).obj M ⟶ N)

/-- At a parameter, specialize a relative homomorphism with source
expressed as the pullback along the image parameter. -/
def parameterMap (x : U ⟶ T) :
    (baseChange (x ≫ q)).obj M ⟶ (baseChange x).obj N :=
  (pullbackComparison q x _ rfl M).inv ≫ (baseChange x).map m

/-- A change of parameter scheme induces a commutative square, with both
vertical identifications given by the canonical pullback comparisons. -/
theorem parameterMap_natural (x : U ⟶ T) (a : V ⟶ U) (y : V ⟶ T) (h : a ≫ x = y) :
    (baseChange a).map (parameterMap q m x) ≫ (pullbackComparison x a y h N).hom =
      (pullbackComparison (x ≫ q) a (y ≫ q)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) h)) M).hom ≫ parameterMap q m y := by
  unfold parameterMap
  rw [Functor.map_comp, Category.assoc, pullbackComparison_naturality]
  have he := (pullbackComparison_assoc q a x y h M).symm
  rw [← Iso.eq_comp_inv] at he
  rw [he, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, (baseChange a).map_id, Category.id_comp]
  simp only [Category.assoc]

/-- Invertibility at the second parameter detects invertibility after
pulling the specialization back to that parameter. -/
theorem parameterMap_isIso_iff (x : U ⟶ T) (a : V ⟶ U) (y : V ⟶ T) (h : a ≫ x = y) :
    IsIso ((baseChange a).map (parameterMap q m x)) ↔ IsIso (parameterMap q m y) := by
  rw [← isIso_comp_right_iff _ (pullbackComparison x a y h N).hom,
    parameterMap_natural, isIso_comp_left_iff]

namespace DiscMapExtension

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
    {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    {G' H' : GroupScheme (Spec (CommRingCat.of (PowerSeries L)))}
    {f : G ⟶ H} {g : G' ⟶ H'} (e : DiscMapExtension f g)

local notation "κ" => CommRingCat.of K
local notation "discExt" => Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K L)))

/-- Specializing over a disc commutes with extending its coefficients. -/
def ofParameter (x : Spec (CommRingCat.of (PowerSeries K)) ⟶ T)
    (y : Spec (CommRingCat.of (PowerSeries L)) ⟶ T) (h : discExt ≫ x = y) :
    DiscMapExtension (parameterMap q m x) (parameterMap q m y) where
  source := pullbackComparison (x ≫ q) discExt (y ≫ q)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) h)) M
  target := pullbackComparison x discExt y h N
  comm := parameterMap_natural q m x discExt y h

/-- Identify the extended map with a map in different coordinates. -/
def transport {G'' H'' : GroupScheme (Spec (CommRingCat.of (PowerSeries L)))}
    {g' : G'' ⟶ H''} (i : G' ≅ G'') (j : H' ≅ H'') (w : g ≫ j.hom = i.hom ≫ g') :
    DiscMapExtension f g' where
  source := e.source ≪≫ i
  target := e.target ≪≫ j
  comm := by simp only [Iso.trans_hom, ← Category.assoc, e.comm]; rw [Category.assoc, w, Category.assoc]

private theorem iterated_iff {S T U : Scheme.{u}} (p : T ⟶ S) (q : U ⟶ T)
    (r : U ⟶ S) (h : q ≫ p = r) {M N : GroupScheme S} (m : M ⟶ N) :
    IsIso ((baseChange q).map ((baseChange p).map m)) ↔ IsIso ((baseChange r).map m) := by
  rw [← isIso_comp_right_iff _ (Descent.pullbackComparison p q r h N).hom,
    Descent.pullbackComparison_naturality, isIso_comp_left_iff]

private theorem field_iff (L : Type u) [Field L] [Algebra K L]
    {M N : GroupScheme (Spec κ)} (m : M ⟶ N) :
    IsIso m ↔ IsIso ((baseChange (Spec.algebraMap K L)).map m) := by
  have hj : Flat (Spec.algebraMap K L) ∧ Surjective (Spec.algebraMap K L) := by
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap K L))).2
    change (algebraMap K L).FaithfullyFlat
    rw [RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance
  have := hj.1
  have := hj.2
  exact ⟨fun _ => inferInstance, fun _ => isIso_of_baseChange (Spec.algebraMap K L) m⟩

include e in
/-- The generic isomorphism condition is detected after extending coefficients. -/
theorem generic_iff :
    IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f) ↔
    IsIso ((baseChange (Spec.algebraMap (PowerSeries L) (LaurentSeries L))).map g) := by
  let i : CommAlgCat.of K K ⟶ CommAlgCat.of K L := CommAlgCat.ofHom (Algebra.ofId K L)
  let : Algebra (LaurentSeries K) (LaurentSeries L) := (laurentMap (k := κ) i).toAlgebra
  let j := Spec.algebraMap (LaurentSeries K) (LaurentSeries L)
  let p := Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K L)))
  let genMap := Spec.algebraMap (PowerSeries K) (LaurentSeries K)
  let genMap' := Spec.algebraMap (PowerSeries L) (LaurentSeries L)
  have h : genMap' ≫ p = j ≫ genMap := by
    unfold genMap' p j genMap Spec.algebraMap
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (laurentMap_coe (k := κ) i x).symm
  have h₁ : IsIso ((baseChange genMap).map f) ↔ IsIso ((baseChange j).map ((baseChange genMap).map f)) :=
    field_iff (LaurentSeries L) _
  have h₂ := congrArg ((baseChange genMap').map) e.comm
  rw [Functor.map_comp, Functor.map_comp] at h₂
  rw [h₁, iterated_iff genMap j _ rfl f, ← iterated_iff p genMap' _ h f,
    ← isIso_comp_right_iff _ ((baseChange genMap').map e.target.hom), h₂, isIso_comp_left_iff]

end DiscMapExtension

end Langlands.GroupScheme.Loop
