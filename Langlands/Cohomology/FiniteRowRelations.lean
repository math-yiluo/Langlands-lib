import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherenceClosure

/-! # Finite local generators of relations of a row -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SheafOfModules
open Stacks.SheafOfModules

namespace Langlands.Cohomology

variable {X : TopCat.{0}} {R : Sheaf (Opens.grothendieckTopology (X : Type)) RingCat.{0}}
  {M : SheafOfModules.{0} R} {U : Opens X} {I : Type} [Fintype I]

/-- Every relation between the sections of a row is locally a combination
of the indicated finite family of relations. -/
structure FiniteRowRelations (s : I → ToType (M.val.obj (op U))) (x : U) where
  nhd : Opens X
  inclusion : nhd ⟶ U
  mem_nhd : x.val ∈ nhd
  Rel : Type
  fintypeRel : Fintype Rel
  row : Rel → I → ToType (R.obj.obj (op nhd))
  isRelation (l : Rel) : ∑ j, row l j • res M inclusion (s j) = 0
  generates {W : Opens X} (a : W ⟶ nhd) (t : I → ToType (R.obj.obj (op W)))
      (ht : ∑ j, t j • res M (a ≫ inclusion) (s j) = 0) (y : W) :
    ∃ (T : Opens X) (b : T ⟶ W) (_ : y.val ∈ T) (c : Rel → ToType (R.obj.obj (op T))),
      ∀ j, resR R b (t j) = ∑ l, c l * resR R (b ≫ a) (row l j)

attribute [instance] FiniteRowRelations.fintypeRel

private abbrev relationSheaf (s : I → ToType (M.val.obj (op U))) := kernel (freeToOver M s)

private def relationCoords [DecidableEq I] (s : I → ToType (M.val.obj (op U)))
    (V : Over U) (t : ToType ((relationSheaf s).val.obj (op V))) :
    I → ToType (R.obj.obj (op V.left)) :=
  coordsOver V ((kernel.ι (freeToOver M s)).val.app (op V) t)

private theorem relationCoords_isRelation [DecidableEq I]
    (s : I → ToType (M.val.obj (op U))) (V : Over U)
    (t : ToType ((relationSheaf s).val.obj (op V))) :
    ∑ j, relationCoords s V t j • res M V.hom (s j) = 0 := by
  rw [← freeToOver_app_ofCoordsOver M s V, relationCoords]
  change _ = (0 : ToType ((M.over U).val.obj (op V)))
  rw [ofCoordsOver_coordsOver]
  change (kernel.ι (freeToOver M s) ≫ freeToOver M s).val.app (op V) t = 0
  rw [kernel.condition]
  exact zero_app_apply _ _

private theorem relationCoords_exists [DecidableEq I] (s : I → ToType (M.val.obj (op U)))
    (V : Over U) (r : I → ToType (R.obj.obj (op V.left)))
    (hr : ∑ j, r j • res M V.hom (s j) = 0) :
    ∃ t, relationCoords s V t = r := by
  obtain ⟨t, ht⟩ := exists_kernel_section (freeToOver M s) (op V) (ofCoordsOver V r)
    ((freeToOver_app_ofCoordsOver M s V r).trans hr)
  refine ⟨t, funext fun j => ?_⟩
  rw [relationCoords, ht]
  exact congrFun (freeCoord_freeMk (S := R.over U) (op V) r) j

private theorem relationCoords_injective [DecidableEq I]
    (s : I → ToType (M.val.obj (op U))) (V : Over U) :
    Function.Injective (relationCoords s V) := by
  intro t t' h
  apply PresheafOfModules.injective_of_mono
    ((SheafOfModules.forget (R.over U)).map (kernel.ι (freeToOver M s))) (op V)
  change (kernel.ι (freeToOver M s)).val.app (op V) t =
    (kernel.ι (freeToOver M s)).val.app (op V) t'
  rw [← ofCoordsOver_coordsOver V ((kernel.ι (freeToOver M s)).val.app (op V) t),
    ← ofCoordsOver_coordsOver V ((kernel.ι (freeToOver M s)).val.app (op V) t')]
  exact congrArg (ofCoordsOver V) h

omit [Fintype I] in
private theorem relationCoords_res [DecidableEq I] (s : I → ToType (M.val.obj (op U)))
    {V W : Over U} (a : W ⟶ V) (t : ToType ((relationSheaf s).val.obj (op V))) (j : I) :
    relationCoords s W (res (relationSheaf s) a t) j =
      resR R a.left (relationCoords s V t j) := by
  unfold relationCoords res
  rw [PresheafOfModules.naturality_apply]
  exact freeCoord_map a.op _ j

omit [Fintype I] in
private theorem relationCoords_sum_smul [DecidableEq I] (s : I → ToType (M.val.obj (op U)))
    (V : Over U) {J : Type} [Fintype J] (r : J → ToType ((relationSheaf s).val.obj (op V)))
    (a : J → ToType (R.obj.obj (op V.left))) (j : I) :
    relationCoords s V (∑ l, (show ToType ((R.over U).obj.obj (op V)) from a l) • r l) j =
      ∑ l, a l * relationCoords s V (r l) j := by
  let k := ((kernel.ι (freeToOver M s) ≫ freeProj j).val.app (op V)).hom
  change k (∑ l, (show ToType ((R.over U).obj.obj (op V)) from a l) • r l) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ =>
    k.map_smul (show ToType ((R.over U).obj.obj (op V)) from a l) (r l)

private theorem slice_cover {J : Type} (V : J → Over U)
    (hV : ∀ x : U, ∃ i, x.val ∈ (V i).left) :
    ((Opens.grothendieckTopology X).over U).CoversTop V := by
  intro W
  rw [GrothendieckTopology.mem_over_iff, Opens.mem_grothendieckTopology]
  intro x hxW
  obtain ⟨i, hi⟩ := hV ⟨x, leOfHom W.hom hxW⟩
  refine ⟨W.left ⊓ (V i).left, homOfLE inf_le_left, ?_, hxW, hi⟩
  rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff]
  exact ⟨i, ⟨Over.homMk (homOfLE inf_le_right)⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem exists_generating_row_over (K : SheafOfModules.{0} (R.over U))
    [K.IsFiniteType] (x : U) :
    ∃ (Z : Over U) (_ : x.val ∈ Z.left) (J : Type) (_ : Fintype J)
      (r : J → ToType (K.val.obj (op Z))), Epi (freeToOver K r) := by
  obtain ⟨P, hP⟩ := IsFiniteType.exists_localGeneratorsData K
  have hcover := P.coversTop (Over.mk (𝟙 U))
  rw [GrothendieckTopology.mem_over_iff, Opens.mem_grothendieckTopology] at hcover
  obtain ⟨V, i, hi, hx⟩ := hcover x.val x.property
  rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff] at hi
  obtain ⟨l, ⟨a⟩⟩ := hi
  let Z := P.X l
  have hxZ : x.val ∈ Z.left := a.left.le hx
  let σ := P.generators l
  have hfin : Finite σ.I := (hP.isFiniteType l).finite
  let r (k : σ.I) : ToType (K.val.obj (op Z)) := (σ.s k).eval (op (Over.mk (𝟙 Z)))
  have hq : σ.π = freeToOver K r := freeHomEquiv_symm_eq_freeToOver K σ.s
  exact ⟨Z, hxZ, σ.I, Fintype.ofFinite _, r, hq ▸ σ.epi⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem exists_combination_over (K : SheafOfModules.{0} (R.over U))
    {Z : Over U} {J : Type} [Fintype J]
    (r : J → ToType (K.val.obj (op Z))) [Epi (freeToOver K r)]
    {A : Over U} (a : A ⟶ Z) (v : ToType (K.val.obj (op A))) (y : A.left) :
    ∃ (T : Opens X) (b : T ⟶ A.left) (_ : y.val ∈ T)
      (c : J → ToType (R.obj.obj (op T))),
      let B : Over U := Over.mk (b ≫ A.hom)
      let b' : B ⟶ A := Over.homMk b
      res K b' v = ∑ k, (show ToType ((R.over U).obj.obj (op B)) from c k) • res K (b' ≫ a) (r k) := by
  classical
  let V : Over Z := Over.mk a
  have hlocal := EpiMono.imageSieve_mem_of_epi (freeToOver K r) (V := V) v
  rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
    Opens.mem_grothendieckTopology] at hlocal
  obtain ⟨T, b, hb, hy⟩ := hlocal y.val y.property
  rw [Sieve.overEquiv_iff, Sieve.overEquiv_iff] at hb
  obtain ⟨w, hw⟩ := hb
  let T' : Over U := Over.mk (b ≫ A.hom)
  let b' : T' ⟶ A := Over.homMk b
  let T'' : Over Z := Over.mk (b' ≫ a)
  let c : J → ToType (R.obj.obj (op T)) :=
    freeCoord (S := (R.over U).over Z) (op T'') w
  refine ⟨T, b, hy, c, ?_⟩
  change (freeToOver K r).val.app (op T'') w = res K b' v at hw
  change res K b' v = ∑ k, (show ToType ((R.over U).obj.obj (op T')) from c k) •
    res K T''.hom (r k)
  exact hw.symm.trans <| (congrArg ((freeToOver K r).val.app (op T''))
    (show ofCoordsOver T'' c = w from freeMk_freeCoord (op T'') w).symm).trans
      (freeToOver_app_ofCoordsOver K r T'' c)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Finite type of the kernel of a row gives finite local generators
of its relations. -/
theorem finiteRowRelations_of_isFiniteType (s : I → ToType (M.val.obj (op U)))
    [(kernel (freeToOver M s)).IsFiniteType] (x : U) :
    Nonempty (FiniteRowRelations s x) := by
  classical
  let K := relationSheaf s
  obtain ⟨Z, hxZ, J, hJ, r, hr⟩ := exists_generating_row_over K x
  refine ⟨⟨Z.left, Z.hom, hxZ, J, hJ, fun k => relationCoords s Z (r k),
    fun k => relationCoords_isRelation s Z (r k), ?_⟩⟩
  intro W a t ht y
  let A : Over U := Over.mk (a ≫ Z.hom)
  let a' : A ⟶ Z := Over.homMk a
  obtain ⟨v, hv⟩ := relationCoords_exists s A t ht
  obtain ⟨T, b, hy, c, hc⟩ := exists_combination_over K r a' v y
  let B : Over U := Over.mk (b ≫ A.hom)
  let b' : B ⟶ A := Over.homMk b
  refine ⟨T, b, hy, c, fun j => ?_⟩
  change res K b' v = ∑ k, (show ToType ((R.over U).obj.obj (op B)) from c k) •
    res K (b' ≫ a') (r k) at hc
  have he := congrArg (fun z => relationCoords s B z j) hc
  rw [relationCoords_sum_smul, relationCoords_res, hv] at he
  exact he.trans (Finset.sum_congr rfl fun k _ => by
    change c k * (show ToType (R.obj.obj (op T)) from
      relationCoords s B (res K (b' ≫ a') (r k)) j) = _
    rw [relationCoords_res]
    rfl)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem isFiniteType_over_of_finiteRowRelations
    {s : I → ToType (M.val.obj (op U))} {x : U} (P : FiniteRowRelations s x) :
    ((relationSheaf s).over (Over.mk P.inclusion)).IsFiniteType := by
  classical
  let K := relationSheaf s
  let Z := Over.mk P.inclusion
  choose r hr using fun l => relationCoords_exists s Z (P.row l) (P.isRelation l)
  let q := freeToOver K (U := Z) r
  have hq : Epi q := by
    refine EpiMono.epi_of_isLocallySurjective q ⟨fun {W} w => ?_⟩
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      Opens.mem_grothendieckTopology]
    intro y hy
    let a := W.hom.left
    let t := relationCoords s W.left w
    have ht : ∑ j, t j • res M (a ≫ P.inclusion) (s j) = 0 := by
      rw [show a ≫ P.inclusion = W.left.hom from Over.w W.hom]
      exact relationCoords_isRelation s _ w
    obtain ⟨T, b, hyT, c, hc⟩ := P.generates a t ht ⟨y, hy⟩
    let B : Over U := Over.mk (b ≫ W.left.hom)
    let b' : B ⟶ W.left := Over.homMk b
    let BZ : Over Z := Over.mk (b' ≫ W.hom)
    refine ⟨T, b, ?_, hyT⟩
    rw [Sieve.overEquiv_iff, Sieve.overEquiv_iff]
    refine ⟨ofCoordsOver BZ c, ?_⟩
    change (freeToOver K r).val.app (op BZ) (ofCoordsOver BZ c) = res K b' w
    apply relationCoords_injective s B
    funext j
    rw [freeToOver_app_ofCoordsOver K r BZ c]
    change relationCoords s B (∑ l, (show ToType ((R.over U).obj.obj (op B)) from c l) •
      res K BZ.hom (r l)) j = _
    rw [relationCoords_sum_smul, relationCoords_res]
    change _ = resR R b (t j)
    rw [hc j]
    apply Finset.sum_congr rfl
    intro l _
    change c l * (show ToType (R.obj.obj (op T)) from
      relationCoords s B (res K BZ.hom (r l)) j) = _
    rw [relationCoords_res, hr]
    rfl
  let σ : (K.over Z).GeneratingSections := ⟨P.Rel, fun l => overSection K (r l), hq⟩
  let : σ.IsFiniteType := ⟨inferInstanceAs (Finite P.Rel)⟩
  exact isFiniteType_of_generatingSections σ

/-- A row has a finite type relation sheaf when its relations are
generated by a finite family near each point. -/
theorem isFiniteType_kernel_of_finiteRowRelations (s : I → ToType (M.val.obj (op U)))
    (h : ∀ x : U, Nonempty (FiniteRowRelations s x)) : (kernel (freeToOver M s)).IsFiniteType := by
  classical
  let P (x : U) := (h x).some
  let V (x : U) : Over U := Over.mk (P x).inclusion
  exact LocalKernel.isFiniteType_of_coversTop _ V
    (slice_cover V fun x => ⟨x, (P x).mem_nhd⟩)
    (fun x => isFiniteType_over_of_finiteRowRelations (P x))

end Langlands.Cohomology
