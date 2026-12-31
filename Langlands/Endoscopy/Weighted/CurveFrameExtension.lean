import Langlands.Endoscopy.Weighted.AdelicFrames
import Langlands.Ngo.Hitchin.PicardFrameMarks
import Langlands.Ngo.FamilyDiscPatchProof
import Langlands.Ngo.FamilyDiscIndexed
import Langlands.GroupScheme.TorsorCartier.AffinePatching

/-! # Extending a generic section from integral frames on the geometric curve -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open Langlands.Ngo.Hitchin.DiscProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000

namespace Langlands.Endoscopy.Weighted.CurveFrame

section
variable {Y : Scheme.{u}} {Z : Over Y}

/-- Apply affine Cartier patching to sections by using the identity as source. -/
theorem cartier_section {I : Y.IdealSheafData} {U D K : Over Y} {i : K ⟶ U} {j : K ⟶ D}
    (h : IsCartierPatch I i j) [IsAffineHom Z.hom]
    (f : U ⟶ Z) (g : D ⟶ Z) (w : i ≫ f = j ≫ g) :
    Nonempty (Over.mk (𝟙 Y) ⟶ Z) := by
  obtain ⟨a,ha,-⟩ := Cartier.affineArrows h (Over.mk (𝟙 Y)) Z (Over.mk (𝟙 U.left))
    (Over.mk (𝟙 D.left)) (Over.mk (𝟙 K.left)) i.left j.left U.hom D.hom
    (show IsAffineHom (𝟙 Y) from inferInstance) (show Flat (𝟙 Y) from inferInstance)
    inferInstance (IsPullback.id_vert _) (IsPullback.id_vert _) (IsPullback.id_vert _)
    (IsPullback.id_vert _) ((Over.w i).trans (Over.w j).symm) f.left g.left
    (by simp) (by simp) (congrArg Over.Hom.left w)
  exact ⟨Over.homMk a ha.1⟩

variable [IsIntegral Y] [LocallyOfFiniteType Z.hom]
  (p : Over.mk (Y.fromSpecStalk (genericPoint Y)) ⟶ Z)

/-- Pull the spread section and the generic frame back to a common test. -/
theorem spread_compat {A V : Over Y} (h : Set.range A.hom ⊆ (spreadFrame p).domain)
    (i : V ⟶ A) (j : V ⟶ Over.mk (Y.fromSpecStalk (genericPoint Y))) :
    i ≫ spreadAt p h = j ≫ p := by
  have hy : genericPoint Y ∈ (spreadFrame p).domain :=
    (genericPoint_specializes _).mem_open (spreadFrame p).domain.2
      (spreadFrame p).dense_domain.nonempty.choose_spec
  let t := (spreadFrame p).domain.fromSpecStalkOfMem (genericPoint Y) hy
  have he : t ≫ (spreadFrame p).hom = p.left := spreadFrame_generic p
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left, ← he]
  unfold spreadAt
  simp only [Over.homMk_left, ← Category.assoc]
  congr 1
  apply (cancel_mono (spreadFrame p).domain.ι).mp
  rw [Category.assoc, IsOpenImmersion.lift_fac, Over.w, Category.assoc,
    Scheme.Opens.fromSpecStalkOfMem_ι]
  exact (Over.w j).symm
end

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

abbrev Places := {x : X.left // IsClosed ({x} : Set X.left)}
abbrev coeffs (k : Type u) [Field k] := CommAlgCat.of k (AlgebraicClosure k)
abbrev geom := curve X (coeffs k)

variable (δ : ∀ x : Places X, Coordinate X x.val)

abbrev disc (x : Places X) : Over (geom X) := Over.mk (discMap X x.val (coeffs k) (δ x))

abbrev punct (x : Places X) : Over (geom X) :=
  Over.mk ((Loop.puncture (atPoint X x.val (coeffs k))).left ≫ (disc X δ x).hom)

abbrev incl (x : Places X) : punct X δ x ⟶ disc X δ x :=
  Over.homMk (Loop.puncture (atPoint X x.val (coeffs k))).left rfl

variable [IsIntegral (geom X)]

abbrev generic : Over (geom X) := Over.mk ((geom X).fromSpecStalk (genericPoint (geom X)))

/-- All the geometric discs over a closed point are kept together. -/
def diagram (b : ∀ x, punct X δ x ⟶ generic X) : FrameDiagram (geom X) (Places X) where
  generic := generic X
  disc := disc X δ
  puncture := punct X δ
  field := b
  incl := incl X δ

variable [NoetherianSpace (geom X)] [SmoothOfRelativeDimension 1 X.hom]
  {Z : Over (geom X)} [LocallyOfFiniteType Z.hom]

/-- The exceptional points of the spread project to a finite set of closed places. -/
theorem spread_places (p : generic X ⟶ Z) :
    ∃ s : Finset X.left, ∃ hs : ∀ x : s, IsClosed ({x.val} : Set X.left),
      Set.range (away X (coeffs k) s hs).hom ⊆ (spreadFrame p).domain := by
  let f := (family X (FamilyDisc.test (coeffs k))).hom
  have : IsIntegralHom (FamilyDisc.test (coeffs k)).hom := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    exact IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : IsIntegralHom f := inferInstanceAs
    (IsIntegralHom (pullback.snd (FamilyDisc.test (coeffs k)).hom X.hom))
  have h := spreadFrame_complement (X := geom X) (k := AlgebraicClosure k)
    (pullback.fst (FamilyDisc.test (coeffs k)).hom X.hom) p
  let s := (h.1.image f).toFinset
  have hs (x : s) : IsClosed ({x.val} : Set X.left) := by
    obtain ⟨y,hy,e⟩ := (Set.Finite.mem_toFinset _).mp x.property
    rw [← e, ← Set.image_singleton]
    exact f.isClosedMap _ (h.2 y hy)
  refine ⟨s,hs,?_⟩
  change Set.range (f ⁻¹ᵁ (marks X s hs).compl).ι ⊆ _
  rw [Scheme.Opens.range_ι]
  intro y hy
  by_contra hny
  exact (show f y ∉ s from hy) ((Set.Finite.mem_toFinset _).mpr ⟨y,hny,rfl⟩)

variable [PerfectField k] [IsSeparated X.hom] (b : ∀ x, punct X δ x ⟶ generic X)

/-- Compatible integral frames on all discs give a global section of an affine target. -/
theorem section_of_frames [IsAffineHom Z.hom] (p : generic X ⟶ Z)
    (q : ∀ x, disc X δ x ⟶ Z) (hq : ∀ x, incl X δ x ≫ q x = b x ≫ p) :
    Nonempty (Over.mk (𝟙 _) ⟶ Z) := by
  obtain ⟨s,hs,hs'⟩ := spread_places X p
  let x : s → Places X := fun t => ⟨t.val,hs t⟩
  let d : ∀ t : s, Coordinate X t.val := fun t => δ (x t)
  let i := intoAway X s hs d (coeffs k) cartierDiagramStatement
  let j := intoDiscs X (coeffs k) s d
  let g : discs X (coeffs k) s d ⟶ Z :=
    Over.homMk (Sigma.desc (fun t : s => (q (x t)).left)) (by
      apply Sigma.hom_ext
      intro t
      rw [Sigma.ι_comp_desc_assoc, ι_discs]
      exact Over.w (q (x t)))
  refine cartier_section (isCartierPatch X s hs d cartierDiagramStatement (coeffs k))
    (spreadAt p hs') g ?_
  apply Over.OverMorphism.ext
  apply Sigma.hom_ext
  intro t
  let a := punctureι X (coeffs k) s d t
  have ha : a ≫ (i ≫ spreadAt p hs') = a ≫ (j ≫ g) := by
    rw [← Category.assoc, spread_compat p hs' (a ≫ i) (b (x t)), ← hq,
      ← Category.assoc, puncture_square, Category.assoc]
    have hg : discι X (coeffs k) s d t ≫ g = q (x t) :=
      Over.OverMorphism.ext (Sigma.ι_comp_desc _ _)
    rw [hg]
    rfl
  exact congrArg Over.Hom.left ha

/-- The unit transition gives a section on the whole geometric curve. -/
theorem extend {H : GroupScheme (geom X)} [IsAffineHom H.X.hom] (F : FppfTorsor H)
    (h : FrameDiagram.Realizes (L := diagram X δ b) 1 F) :
    Nonempty (Over.mk (𝟙 _) ⟶ F.X) := by
  have := F.affine
  have := F.lfp
  obtain ⟨p,q,hq⟩ := h
  refine section_of_frames X δ b p q fun x => ?_
  have he := hq x
  rw [Pi.one_apply, one_smul] at he
  exact he

end Langlands.Endoscopy.Weighted.CurveFrame
