import Langlands.Stabilization.Geometric.LeviHeightHaar
import Langlands.Stabilization.Geometric.LeviParabolicTopology

/-! # Unimodularity of the Levi and radical intersections -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open Langlands.Aubert.General
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

namespace HeightHaar

section Intersection

variable {X Y : Type u} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    (D : Subgroup Y) (f : X →* Y) (hf : IsClosedEmbedding f)

/-- The preimage of a subgroup under a closed embedding is topologically
isomorphic to the image cut down by that subgroup. -/
def intersectionEquiv (hf : IsClosedEmbedding f) :
    D.comap f ≃ₜ* f.range.subgroupOf D := by
  let g : D.comap f →* f.range.subgroupOf D :=
    ⟨⟨fun x => ⟨⟨f x.val,x.property⟩,⟨x.val,rfl⟩⟩,Subtype.ext (Subtype.ext (map_one f))⟩,
      fun x y => Subtype.ext (Subtype.ext (map_mul f x.val y.val))⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun x y e => Subtype.ext (hf.injective (congrArg (fun a => a.val.val) e))
    · intro a
      obtain ⟨x,hx⟩ := a.property
      change f x = a.val.val at hx
      exact ⟨⟨x,show f x ∈ D from hx.symm ▸ a.val.property⟩,Subtype.ext (Subtype.ext hx)⟩
  let e := MulEquiv.ofBijective g hg
  refine { toMulEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact (hf.continuous.comp continuous_subtype_val).subtype_mk
      (fun x : D.comap f => x.property) |>.subtype_mk (fun x => ⟨x.val,rfl⟩)
  · apply IsInducing.subtypeVal.continuous_iff.mpr
    apply hf.isEmbedding.isInducing.continuous_iff.mpr
    have eq : f ∘ Subtype.val ∘ e.invFun = (fun x : f.range.subgroupOf D => x.val.val) :=
      funext fun a => congrArg (fun b => b.val.val) (e.apply_symm_apply a)
    have h : Continuous (fun x : f.range.subgroupOf D => x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact h.congr (congrFun eq.symm)

include hf in
theorem intersection_modular [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
    [IsTopologicalGroup Y] [T2Space Y] [D.Normal]
    (hd : IsClosed (D : Set Y)) [LocallyCompactSpace (f.range.subgroupOf D)]
    (h : ∀ x : X, modularCharacter x = 1) (a : f.range.subgroupOf D) :
    modularCharacter a = 1 := by
  have hc : IsClosed (D.comap f : Set X) := hd.preimage hf.continuous
  have : LocallyCompactSpace (D.comap f) := hc.locallyCompactSpace
  obtain ⟨x,rfl⟩ := (intersectionEquiv D f hf).surjective a
  rw [modularCharacter_continuousMulEquiv]
  exact closed_normal _ hc h x

end Intersection

section Coefficient

variable {F : Type u} [Field F] [NumberField F]
    (X : GroupScheme (Spec (CommRingCat.of F))) [IsAffine X.X.left] [LocallyOfFiniteType X.X.hom]

local instance coeffTopology (v : Place F) :
    TopologicalSpace (X.affinePoints (CommAlgCat.of F (AtPlace F v))) :=
  X.affinePointsTopologicalSpace _

local instance coeffGroup (v : Place F) :
    IsTopologicalGroup (X.affinePoints (CommAlgCat.of F (AtPlace F v))) := by
  exact X.affinePointsIsTopologicalGroup _

local instance coeffT2 (v : Place F) : T2Space (X.affinePoints (CommAlgCat.of F (AtPlace F v))) := by
  exact X.affinePointsT2Space _

local instance coeffCompact (v : Place F) :
    LocallyCompactSpace (X.affinePoints (CommAlgCat.of F (AtPlace F v))) := by
  let := OrbitalLift.place_locallyCompact v
  exact X.affinePointsLocallyCompactSpace _

theorem unipotent_modular (hs : Smooth X.X.hom) (hu : IsUnipotent X) (V : Finset (Place F))
    (a : ∀ v : V, X.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :
    modularCharacter a = 1 := by
  have h (v : Place F) (x : X.affinePoints (CommAlgCat.of F (AtPlace F v))) :
      modularCharacter x = 1 := by
    cases v with
    | inl w => exact place_unipotent X hs hu (.inl w) x
    | inr w => exact place_unipotent X hs hu (.inr w) x
  rw [ProductMeasure.modularCharacter_pi]
  exact Finset.prod_eq_one fun v _ => h v.val (a v)

end Coefficient
end HeightHaar

namespace GlobalLeviEmbedding

attribute [local instance] Component.pointTopology component_group component_hausdorff
  HeightHaar.coeffTopology HeightHaar.coeffGroup HeightHaar.coeffT2 HeightHaar.coeffCompact
  component_locallyCompact GeometricTests.partTopology OrbitalLift.place_locallyCompact
  GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact

variable {F : Type u} [Field F] [NumberField F] {G M : GlobalKGroup F}
    (m : GlobalLeviEmbedding M G) (Z : GlobalCentralTorus G) (V : Finset (Place F)) (i : M.Index)

theorem ambientLevi_modular (a : m.ambientLevi Z V i) :
    have : LocallyCompactSpace (m.ambientLevi Z V i) := (m.closed_ambientLevi Z V i).locallyCompactSpace
    modularCharacter a = 1 := by
  have := Z.normal_domain V (G.indices V (m.index i))
  have hc : LocallyCompactSpace (m.ambientLevi Z V i) := (m.closed_ambientLevi Z V i).locallyCompactSpace
  unfold ambientLevi at hc
  exact HeightHaar.intersection_modular _ _ (m.closed_componentMap V i)
    (OrbitalLift.closed_domain Z V _) (HeightHaar.product_modular M V _) a

variable {m i} (R : m.RationalParabolic i)

theorem RationalParabolic.radicalGroup_modular (a : R.radicalGroup Z V) :
    have : LocallyCompactSpace (R.radicalGroup Z V) := (R.closed_radicalGroup Z V).locallyCompactSpace
    modularCharacter a = 1 := by
  have := Z.normal_domain V (G.indices V (m.index i))
  have hc : LocallyCompactSpace (R.radicalGroup Z V) := (R.closed_radicalGroup Z V).locallyCompactSpace
  unfold RationalParabolic.radicalGroup at hc
  have : IsAffineHom R.P.X.hom := R.levi.isAffineHom
  have : IsClosedImmersion R.j.hom.hom.left := R.radical.1.isClosedSubgroup
  have : IsClosedImmersion R.p.hom.hom.left := R.parabolic.isClosedSubgroup
  have : IsAffineHom R.U.X.hom := by
    have ha : IsAffineHom (R.j.hom.hom.left ≫ R.P.X.hom) := inferInstance
    simpa only [Over.w] using ha
  have : IsAffine R.U.X.left := isAffine_of_isAffineHom R.U.X.hom
  have : Smooth R.U.X.hom := R.radical.1.smooth
  have : IsClosedImmersion (R.j ≫ R.p).hom.hom.left := by
    change IsClosedImmersion (R.j.hom.hom.left ≫ R.p.hom.hom.left)
    infer_instance
  exact HeightHaar.intersection_modular _ _ (G.closed_coefficientHom V (m.index i) (R.j ≫ R.p))
    (OrbitalLift.closed_domain Z V _)
    (HeightHaar.unipotent_modular R.U R.radical.1.smooth R.radical.1.isUnipotent V) a

end GlobalLeviEmbedding
end Langlands.Stabilization.Geometric
