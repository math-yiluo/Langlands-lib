import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic

/-!
# Coherence from local relations of rows of sections

Local generation of relations gives finite type kernels of morphisms from finite
free sheaves to the unit sheaf of modules.
-/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SheafOfModules
open Stacks.SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

variable {X : TopCat.{0}} (O : X.Sheaf CommRingCat.{0})

private abbrev rings : Sheaf (Opens.grothendieckTopology X) RingCat.{0} :=
  (sheafCompose _ (forget₂ CommRingCat RingCat)).obj O

/-- Every row of sections has, near each point, finitely many relations that
generate all relations locally. -/
def HasLocallyGeneratedRowRelations : Prop :=
  ∀ (U : Opens X) (I : Type) [Fintype I] (f : I → O.presheaf.obj (op U)) (x : U),
    ∃ (V : Opens X) (i : V ⟶ U) (_ : x.val ∈ V)
      (k : ℕ) (r : Fin k → I → O.presheaf.obj (op V)),
      (∀ l, ∑ j, O.presheaf.map i.op (f j) * r l j = 0) ∧
      ∀ (W : Opens X) (a : W ⟶ V) (t : I → O.presheaf.obj (op W)),
        (∑ j, O.presheaf.map (a ≫ i).op (f j) * t j = 0) →
        ∀ y : W, ∃ (T : Opens X) (b : T ⟶ W) (_ : y.val ∈ T)
          (c : Fin k → O.presheaf.obj (op T)),
          ∀ j, O.presheaf.map b.op (t j) = ∑ l, c l * O.presheaf.map (b ≫ a).op (r l j)

variable {O}

private theorem row_apply {U : Opens X} {I : Type} [Fintype I]
    (f : I → O.presheaf.obj (op U)) (W : Over U) (t : I → O.presheaf.obj (op W.left)) :
    (freeToOver (unit (rings O)) f).val.app (op W) (freeMk (S := (rings O).over U) (op W) t) =
      ∑ j, O.presheaf.map W.hom.op (f j) * t j := by
  refine (freeToOver_app_freeMk (unit (rings O)) f (op W) t).trans ?_
  change (∑ j, t j * O.presheaf.map W.hom.op (f j)) = _
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

set_option maxHeartbeats 1200000 in
private theorem finite_generators_kernel_over {U V : Opens X} {I : Type} [Fintype I]
    (f : I → O.presheaf.obj (op U)) (i : V ⟶ U) (k : ℕ)
    (r : Fin k → I → O.presheaf.obj (op V))
    (hr : ∀ l, ∑ j, O.presheaf.map i.op (f j) * r l j = 0)
    (hgen : ∀ (W : Opens X) (a : W ⟶ V) (t : I → O.presheaf.obj (op W)),
      (∑ j, O.presheaf.map (a ≫ i).op (f j) * t j = 0) →
      ∀ y : W, ∃ (T : Opens X) (b : T ⟶ W) (_ : y.val ∈ T)
        (c : Fin k → O.presheaf.obj (op T)),
        ∀ j, O.presheaf.map b.op (t j) = ∑ l, c l * O.presheaf.map (b ≫ a).op (r l j)) :
    ((kernel (freeToOver (unit (rings O)) f)).over (Over.mk i)).IsFiniteType := by
  classical
  let g := freeToOver (unit (rings O)) f
  let K := kernel g
  let Z := Over.mk i
  let KZ := K.over Z
  let ι := kernel.ι g
  let rZ (l : Fin k) : I → ToType (((rings O).over U).obj.obj (op Z)) := r l
  obtain ⟨s, hs⟩ : ∃ s : Fin k → ToType (K.val.obj (op Z)),
      ∀ l, ι.val.app (op Z) (s l) = freeMk (op Z) (rZ l) :=
    Classical.axiomOfChoice fun l =>
      exists_kernel_section g (op Z) (freeMk (op Z) (rZ l))
        ((row_apply f Z (r l)).trans (hr l))
  let q := freeToOver K (U := Z) s
  have hq : Epi q := by
    apply EpiMono.epi_of_isLocallySurjective
    refine ⟨fun {W} w => ?_⟩
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      Opens.mem_grothendieckTopology]
    intro y hy
    let a := W.hom.left
    let z := ι.val.app (op W.left) w
    let t : I → O.presheaf.obj (op W.left.left) := freeCoord (op W.left) z
    have ht : ∑ j, O.presheaf.map (a ≫ i).op (f j) * t j = 0 := by
      rw [show a ≫ i = W.left.hom from Over.w W.hom, ← row_apply f W.left t,
        show freeMk (op W.left) t = z from freeMk_freeCoord _ _]
      change (ι ≫ g).val.app (op W.left) w = 0
      rw [kernel.condition]
      exact zero_app_apply _ _
    obtain ⟨T, b, hyT, c, hc⟩ := hgen W.left.left a t ht ⟨y, hy⟩
    let B : Over U := Over.mk (b ≫ W.left.hom)
    let b' : B ⟶ W.left := Over.homMk b
    let BZ : Over Z := Over.mk (b' ≫ W.hom)
    let bZ : BZ ⟶ W := Over.homMk b'
    refine ⟨T, b, ?_, hyT⟩
    rw [Sieve.overEquiv_iff, Sieve.overEquiv_iff]
    refine ⟨freeMk (op BZ) c, ?_⟩
    change q.val.app (op BZ) (freeMk (op BZ) c) = K.val.map b'.op w
    apply PresheafOfModules.injective_of_mono ((SheafOfModules.forget ((rings O).over U)).map ι)
      (op B)
    change ι.val.app (op B) (q.val.app (op BZ) (freeMk (op BZ) c)) =
      ι.val.app (op B) (K.val.map b'.op w)
    rw [freeToOver_app_freeMk K s (op BZ) c]
    let d : Fin k → ToType (((rings O).over U).obj.obj (op B)) := c
    let v (l : Fin k) : ToType (K.val.obj (op B)) := K.val.map BZ.hom.op (s l)
    change ι.val.app (op B) (∑ l, d l • v l) = ι.val.app (op B) (K.val.map b'.op w)
    refine (map_sum (ι.val.app (op B)).hom (fun l => d l • v l) _).trans ?_
    refine Eq.trans ?_ (PresheafOfModules.naturality_apply ι.val b'.op w).symm
    let rB (l : Fin k) (j : I) : ToType (((rings O).over U).obj.obj (op B)) :=
      O.presheaf.map (b ≫ a).op (r l j)
    have hterm (l : Fin k) :
        ι.val.app (op B) (d l • v l) = freeMk (op B) (fun j => d l * rB l j) := by
      refine ((ι.val.app (op B)).hom.map_smul (d l) (v l)).trans ?_
      have hres' : ι.val.app (op B) (v l) =
          (free (R := (rings O).over U) I).val.map BZ.hom.op (freeMk (op Z) (rZ l)) :=
        (PresheafOfModules.naturality_apply ι.val BZ.hom.op (s l)).trans
          (congrArg (fun e => (free (R := (rings O).over U) I).val.map BZ.hom.op e) (hs l))
      have hres : (free (R := (rings O).over U) I).val.map BZ.hom.op (freeMk (op Z) (rZ l)) =
          freeMk (op B) (rB l) := by
        apply (freeCoord_bijective (S := (rings O).over U) (ι := I) (op B)).1
        rw [freeCoord_freeMk]
        funext j
        rw [freeCoord_map, freeCoord_freeMk]
        rfl
      exact (congrArg (d l • ·) (hres'.trans hres)).trans (freeMk_smul (op B) (d l) _)
    refine (Finset.sum_congr rfl fun l _ => hterm l).trans ?_
    refine (freeMk_sum (S := (rings O).over U) (op B) Finset.univ
      (fun l j => d l * rB l j)).trans ?_
    let e := (free (R := (rings O).over U) I).val.map b'.op z
    refine Eq.trans ?_ (freeMk_freeCoord (S := (rings O).over U) (ι := I) (op B) e)
    apply congrArg (freeMk (S := (rings O).over U) (ι := I) (op B))
    funext j
    exact (hc j).symm.trans (freeCoord_map b'.op z j).symm
  let σ : KZ.GeneratingSections := ⟨Fin k, fun l => overSection K (s l), hq⟩
  let : σ.IsFiniteType := ⟨inferInstanceAs (Finite (Fin k))⟩
  exact Stacks.SheafOfModules.isFiniteType_of_generatingSections σ

/-- Local generation of row relations implies coherence of the unit sheaf. -/
theorem isCoherent_unit_of_hasLocallyGeneratedRowRelations (h : HasLocallyGeneratedRowRelations O) :
    (unit ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj O)).IsCoherent := by
  classical
  apply AlgebraicGeometry.CoherentAbelian.isCoherent_of_stacksIsCoherent
  refine ⟨Stacks.SheafOfModules.isFiniteType_of_generatingSections
    Stacks.AlgebraicGeometry.CoherenceCriteria.unitGeneratingSections, ?_⟩
  intro U I hI g
  let := Fintype.ofFinite I
  obtain ⟨s, rfl⟩ := (freeHomEquiv ((unit (rings O)).over U)).symm.surjective g
  rw [freeHomEquiv_symm_eq_freeToOver]
  let f (j : I) := (s j).eval (op (Over.mk (𝟙 U)))
  choose V i hx k r hr hgen using h U I f
  let Z (x : U) : Over U := Over.mk (i x)
  have hcover : ((Opens.grothendieckTopology X).over U).CoversTop Z := by
    intro W
    rw [GrothendieckTopology.mem_over_iff, Opens.mem_grothendieckTopology]
    intro x hxW
    let xU : U := ⟨x, leOfHom W.hom hxW⟩
    refine ⟨W.left ⊓ V xU, homOfLE inf_le_left, ?_, hxW, hx xU⟩
    rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff]
    exact ⟨xU, ⟨Over.homMk (homOfLE inf_le_right)⟩⟩
  exact LocalKernel.isFiniteType_of_coversTop _ Z hcover fun x =>
    finite_generators_kernel_over f (i x) (k x) (r x) (hr x) (hgen x)

end Langlands.Cohomology.ArtinComparison
