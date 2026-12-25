import Langlands.Ngo.Hitchin.PicardKernelThin
import Langlands.GroupScheme.SchematicHomEquality
import Langlands.AbelianScheme.KernelBaseChange
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
import WeilConjectures.Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Proof that the stack kernel on a geometric curve is thin -/

noncomputable section
set_option autoImplicit false
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin.PicardKernelThin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- Over a flat test scheme, two maps into a separated scheme agree once their composites
with a map which becomes a monomorphism over a schematically dense quasi-compact open
agree. -/
theorem eq_of_comp_eq {Y : Scheme.{u}} (V : Y.Opens) [IsSchemeTheoreticallyDominant V.ι]
    [QuasiCompact V.ι] {A B : Over Y} [IsSeparated A.hom] (j : A ⟶ B)
    [Mono ((Over.pullback V.ι).map j)] {W : Over Y} [Flat W.hom] (u v : W ⟶ A)
    (h : u ≫ j = v ≫ j) : u = v := by
  let W' : Over V.toScheme := Over.mk (pullback.snd W.hom V.ι)
  let c : (Over.map V.ι).obj W' ⟶ W := Over.homMk (pullback.fst W.hom V.ι) pullback.condition
  let adj := Over.mapPullbackAdj V.ι
  have key : c ≫ u = c ≫ v := by
    apply (adj.homEquiv W' A).injective
    apply (cancel_mono ((Over.pullback V.ι).map j)).mp
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_right, Category.assoc,
      Category.assoc, h]
  exact SchematicHomEquality.over_hom_ext u v (pullback.fst W.hom V.ι)
    (congrArg (fun a => a.left) key)

/-- The fibres of the stack kernel are thin over every flat family, as soon as the map of
group schemes is a monomorphism over a schematically dense quasi-compact open and the source
group is separated. -/
theorem thin_of_flat {B : Scheme.{u}} (X : Over B) {J H : CommGroupScheme X.left} (j : J ⟶ H)
    (V : X.left.Opens) [IsSchemeTheoreticallyDominant V.ι] [QuasiCompact V.ι]
    [IsSeparated J.X.hom]
    [Mono ((Over.pullback V.ι).map (CommGroupScheme.groupHom j).hom.hom)]
    (T : Over B) [Flat (family X T).hom] (R R' : picardKernelFiber X j T) :
    Subsingleton (R ⟶ R') := by
  let := kernelAction X j
  let := FppfTorsor.TwistBaseChange.action (family X T).hom J.toGrp H.X
  refine ⟨fun f g => ?_⟩
  obtain ⟨c, hc, -⟩ := R'.P.simplyTransitive f.e.iso.hom g.e.iso.hom
  have h1 : c • R.a.hom = R.a.hom := by
    have e := R'.a.equivariant c f.e.iso.hom
    rw [hc, g.comm, f.comm] at e
    exact e.symm
  let b := (family X T).hom
  let W := R.P.X
  let j' := (CommGroupScheme.groupHom j).hom.hom
  let c' := baseChangePointsEquiv b J.toGrp W c
  have h2 : c' ≫ j' = 1 := by
    have e := congrArg (FppfTorsor.TwistBaseChange.point b H.X W) h1
    rw [FppfTorsor.TwistBaseChange.point_smul b J.toGrp H.X, kernelAction_apply X j] at e
    exact mul_eq_right.mp e
  have h3 : c' = 1 := by
    have : Flat ((Over.map b).obj W).hom := inferInstanceAs (Flat (W.hom ≫ b))
    refine eq_of_comp_eq V j' c' 1 ?_
    rw [h2, MonObj.one_comp]
  have h4 : c = 1 := by
    apply (baseChangePointsEquiv b J.toGrp W).injective
    rw [map_one]
    exact h3
  rw [h4, one_smul] at hc
  apply FppfTorsor.QuotientObject.Hom.ext
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  exact hc

/-- On the base change of a smooth curve to an algebraically closed field, an open whose
complement consists of the geometric points of finitely many marks is dense. -/
theorem dense_of_marks (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (t : Spec (.of Ω) ⟶ Spec (.of k)) (V : (family X (Over.mk t)).left.Opens)
    (S : Finset (Over.mk t ⟶ X))
    (hS : ∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V) :
    Dense (V : Set (family X (Over.mk t)).left) := by
  let p := projection X (Over.mk t)
  have : SmoothOfRelativeDimension 1 p :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst t X.hom))
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : LocallyOfFiniteType p := inferInstance
  have : JacobsonSpace (Spec (.of Ω)) := inferInstance
  have : JacobsonSpace (family X (Over.mk t)).left :=
    LocallyOfFiniteType.jacobsonSpace (Y := Spec (.of Ω)) p
  let c := IsLocalRing.closedPoint Ω
  have closed_mark (x : Over.mk t ⟶ X) : IsClosed {mark X x c} :=
    ((pointEquivClosedPoint p) ⟨mark X x, mark_projection X x⟩).2
  let M := ⋃ x ∈ (S : Set (Over.mk t ⟶ X)), {mark X x c}
  have hM : IsClosed M := S.finite_toSet.isClosed_biUnion (fun x _ => closed_mark x)
  have closed_of_mem {z} (hz : z ∈ M) : IsClosed {z} := by
    obtain ⟨x, -, hx⟩ := Set.mem_iUnion₂.mp hz
    rw [Set.mem_singleton_iff.mp hx]
    exact closed_mark x
  have mem_of_closed (z) (hz : IsClosed {z}) (hzV : z ∉ V) : z ∈ M := by
    let σ := pointOfClosedPoint p z hz
    have hσ : σ ≫ p = 𝟙 _ := pointOfClosedPoint_comp p z hz
    let x : Over.mk t ⟶ X := Over.homMk (σ ≫ pullback.snd t X.hom) (by
      change (σ ≫ pullback.snd t X.hom) ≫ X.hom = t
      rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      change (σ ≫ p) ≫ t = t
      rw [hσ, Category.id_comp])
    have hx : mark X x = σ := by
      apply pullback.hom_ext
      · exact (mark_projection X x).trans hσ.symm
      · exact pullback.lift_snd _ _ _
    have hxz : mark X x c = z := by
      rw [hx]
      exact pointOfClosedPoint_apply p z hz c
    exact Set.mem_biUnion (x := x) ((hS x).mpr (hxz ▸ hzV)) (Set.mem_singleton_iff.mpr hxz.symm)
  have compl_sub : (V : Set (family X (Over.mk t)).left)ᶜ ⊆ M := by
    have hcl := V.isOpen.isClosed_compl
    have h := JacobsonSpace.closure_inter_closedPoints_eq_closure hcl.isLocallyClosed
    rw [hcl.closure_eq] at h
    rw [← h]
    apply closure_minimal _ hM
    rintro z ⟨hzV, hz⟩
    exact mem_of_closed z hz hzV
  rw [dense_iff_inter_open]
  rintro U hU ⟨z, hz⟩
  by_contra hne
  have hUM : U ⊆ M := fun y hy => compl_sub (fun hyV => hne ⟨y, hy, hyV⟩)
  have hco := coheight_eq_of_smoothOfRelativeDimension_of_isClosed p 1 (closed_of_mem (hUM hz))
  have hmax : ¬ IsMax z := fun h => by
    rw [Order.coheight_eq_zero.mpr h] at hco
    simp at hco
  obtain ⟨y, hy⟩ := not_isMax_iff.mp hmax
  have hsp : y ⤳ z := Scheme.le_iff_specializes.mp hy.le
  have hyU : y ∈ U := hsp.mem_open hU hz
  have hzy : z ∈ ({y} : Set _) := hsp.mem_closed (closed_of_mem (hUM hyU)) rfl
  exact hy.ne hzy

end Langlands.Ngo.Hitchin.PicardKernelThin

namespace Langlands.Ngo.Hitchin

open PicardKernelThin in
/-- The stack kernel of a generically invertible map of commutative group schemes on a
geometric curve is thin. -/
theorem picardKernelThin : PicardKernelThinStatement.{u} := by
  intro k _ X _ Ω _ _ t J H j hJa _ V hV S hS T R R'
  let p := projection X (Over.mk t)
  have : SmoothOfRelativeDimension 1 p :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst t X.hom))
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : LocallyOfFiniteType p := inferInstance
  have : IsReduced (family X (Over.mk t)).left := isReduced_of_smooth p
  have : IsLocallyNoetherian (Spec (.of Ω)) := inferInstance
  have : IsLocallyNoetherian (family X (Over.mk t)).left :=
    LocallyOfFiniteType.isLocallyNoetherian (Y := Spec (.of Ω)) p
  have : QuasiCompact V.ι := inferInstance
  have hd := dense_of_marks k X Ω t V S hS
  have : IsDominant V.ι := ⟨by simpa only [DenseRange, Scheme.Opens.range_ι] using hd⟩
  have : IsSchemeTheoreticallyDominant V.ι := IsSchemeTheoreticallyDominant.of_isDominant _
  have : IsAffineHom J.X.hom := hJa
  have : IsSeparated J.X.hom := inferInstance
  have : Mono ((Over.pullback V.ι).map (CommGroupScheme.groupHom j).hom.hom) := by
    let φ := (CommGroupScheme.baseChange V.ι).map j
    have e : (CommGroupScheme.groupHom φ).hom.hom ≫
        (CommGroupScheme.groupHom (inv φ)).hom.hom = 𝟙 _ :=
      congrArg (fun a => (CommGroupScheme.groupHom a).hom.hom) (IsIso.hom_inv_id φ)
    exact (SplitMono.mk _ e).mono
  let X' : Over (Spec (.of Ω)) := Over.mk p
  have : Flat T.hom := inferInstance
  have : Flat (family X' T).hom := inferInstanceAs (Flat (pullback.snd T.hom X'.hom))
  exact thin_of_flat X' j V T R R'

end Langlands.Ngo.Hitchin
