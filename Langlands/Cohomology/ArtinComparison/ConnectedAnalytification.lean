import Langlands.AlgebraicGeometry.LocallyNoetherianConnectedComponentOpenProof
import Langlands.Cohomology.ArtinComparison.Leray
import Langlands.Cohomology.ArtinComparison.UnitConnectedTrivializations
import Langlands.Geometry.EtaleCohomologyDiagram
import Langlands.Geometry.EtaleConstantPullback

/-! # Connectedness of analytification as input to the comparison unit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtalePullback (restriction restrictionComp constantPullbackIso)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The analytification of a connected smooth finite type complex scheme is connected. -/
def ConnectedAnalytificationStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [Smooth X.hom] [QuasiCompact X.hom],
    ConnectedSpace X.left → ConnectedSpace (complexPoints X)

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (x : complexPoints X)

private theorem connectedEtaleRefinement (U : X.left.Etale)
    (z : (complexEtalePoint X x).fiber.obj U) :
    ∃ (V : X.left.Etale) (f : V ⟶ U) (v : (complexEtalePoint X x).fiber.obj V),
      (complexEtalePoint X x).fiber.map f v = z ∧ ConnectedSpace V.left ∧ CompactSpace V.left := by
  let p := complexEtalePoint X x
  let y : U.left := z.left (default : Spec (.of ℂ))
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian (U.hom ≫ X.hom)
  obtain ⟨O, hO, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (Opens.mem_top y : y ∈ (⊤ : U.left.Opens))
  have : IsNoetherianRing Γ(U.left, O) := IsLocallyNoetherian.component_noetherian ⟨O, hO⟩
  have hOn : NoetherianSpace O := noetherianSpace_of_isAffineOpen O hO
  let yO : (O : Set U.left) := ⟨y, hy⟩
  have hopen : IsOpen (connectedComponent yO) :=
    @Langlands.AlgebraicGeometry.isOpen_connectedComponent_of_noetherianSpace O _ hOn yO
  have hcomp : IsCompact (connectedComponent yO) :=
    @TopologicalSpace.NoetherianSpace.isCompact _ _ hOn (connectedComponent yO)
  let C : O.toScheme.Opens := ⟨connectedComponent yO, hopen⟩
  let i : C.toScheme ⟶ U.left := C.ι ≫ O.ι
  let V : X.left.Etale := MorphismProperty.Over.mk ⊤ (i ≫ U.hom) inferInstance
  let f : V ⟶ U := MorphismProperty.Over.homMk i rfl
  have hi : Set.range z.left ⊆ Set.range i := by
    rintro a ⟨b, rfl⟩
    have hb : b = (default : Spec (.of ℂ)) := Subsingleton.elim (α := ↥(Spec (.of ℂ))) _ _
    subst b
    exact ⟨⟨yO, mem_connectedComponent⟩, rfl⟩
  let w := IsOpenImmersion.lift i z.left hi
  have hw : w ≫ i = z.left := IsOpenImmersion.lift_fac i z.left hi
  let v : p.fiber.obj V := Over.homMk w (by
    change w ≫ (i ≫ U.hom) = x.left
    exact (Category.assoc w i U.hom).symm.trans
      ((congrArg (fun a => a ≫ U.hom) hw).trans (Over.w z)))
  refine ⟨V, f, v, Over.OverMorphism.ext hw, ?_, ?_⟩
  · exact isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := yO))
  · exact isCompact_iff_compactSpace.mp hcomp

variable [Smooth X.hom] (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R

private theorem trivializationAt (hconn : ConnectedAnalytificationStatement)
    (F : ModuleSheaf X.left R) (hF : IsFiniteLocallyConstantEtaleSheaf F)
    (U : X.left.Etale) (z : (complexEtalePoint X x).fiber.obj U) :
    ∃ (V : X.left.Etale) (f : V ⟶ U) (v : (complexEtalePoint X x).fiber.obj V) (M : Mod),
      (complexEtalePoint X x).fiber.map f v = z ∧
        ConnectedSpace ((classicalSiteMap X).obj V).left ∧ Finite M ∧
        Nonempty ((restriction V.hom Mod).obj F ≅ (constantSheaf V.left.smallEtaleTopology Mod).obj M) := by
  let p := complexEtalePoint X x
  obtain ⟨W, M, ⟨w, hw⟩, hM, ⟨e⟩⟩ := hF (x.left (default : Spec (.of ℂ)))
  obtain ⟨b, hb, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed W.hom x.left w hw
  have hz : z.left ≫ U.hom = x.left := Over.w z
  let Q : X.left.Etale := MorphismProperty.Over.mk ⊤
    (pullback.fst U.hom W.hom ≫ U.hom) inferInstance
  let a₁ : Q ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom W.hom) rfl
  let a₂ : Q ⟶ W := MorphismProperty.Over.homMk (pullback.snd U.hom W.hom)
    pullback.condition.symm
  let c := pullback.lift z.left b (hz.trans hb.symm)
  have hc : c ≫ pullback.fst U.hom W.hom = z.left := pullback.lift_fst _ _ _
  let q : p.fiber.obj Q := Over.homMk c (by
    change c ≫ (pullback.fst U.hom W.hom ≫ U.hom) = x.left
    exact (Category.assoc c _ _).symm.trans ((congrArg (fun a => a ≫ U.hom) hc).trans hz))
  have hq : p.fiber.map a₁ q = z := Over.OverMorphism.ext hc
  obtain ⟨V, f, v, hv, hV, hVqc⟩ := connectedEtaleRefinement X x Q q
  let T := ((complexEtaleOver X).obj V).left
  have : Smooth T.hom := inferInstanceAs (Smooth (V.hom ≫ X.hom))
  have : CompactSpace T.left := hVqc
  have : QuasiCompact T.hom := inferInstance
  have hT : ConnectedSpace ((classicalSiteMap X).obj V).left := hconn T hV
  let g := f ≫ a₂
  let e' := Langlands.Geometry.EtalePullback.restrictionCongr R
    (MorphismProperty.Over.w g).symm ≪≫ (restrictionComp W.hom Mod g.left).symm
  refine ⟨V, f ≫ a₁, v, M, ?_, hT, hM, ⟨?_⟩⟩
  · rw [p.fiber.map_comp]
    change p.fiber.map a₁ (p.fiber.map f v) = z
    rw [hv, hq]
  · exact e'.app F ≪≫ (restriction g.left Mod).mapIso e ≪≫ (constantPullbackIso g.left Mod).app M

/-- Connectedness of analytification supplies the degree-zero input to Leray. -/
theorem artinComparisonUnit_of_connectedAnalytification (hconn : ConnectedAnalytificationStatement) :
    ArtinComparisonUnitStatement := by
  intro X _ _ R _ F hF
  apply isIso_unit_of_connected_trivializations X R F
  intro x U z
  exact trivializationAt X x R hconn F hF U z

end Langlands.Cohomology.ArtinComparison
