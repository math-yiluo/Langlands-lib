import Langlands.Endoscopy.Weighted.FacetLabelledPinningDescent
import Langlands.Endoscopy.Weighted.FacetLabelledTangent
import Langlands.Endoscopy.Weighted.FacetPinnedRootUnits
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.GroupScheme.GaloisPointTowerBaseChange

/-! # Field descent of normalized chart coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj GeometricLie ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 270000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 130000

namespace Chart

private theorem towerPoint (F l E : Type u) [Field F] [Field l] [Field E]
    [Algebra F l] [Algebra F E] [Algebra l E] [IsScalarTower F l E]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    (x : Lie.AffinePoints (baseChanged l E (baseChanged F l G)) E) :
    Lie.affineBaseChangeEquiv F l G E (Lie.affineBaseChangeEquiv l E (baseChanged F l G) E x) =
      Lie.affineBaseChangeEquiv F E G E (x ≫ (towerBaseChangeIso F l E G).hom.hom.hom) := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, Lie.affineBaseChangeEquiv_left,
    Lie.affineBaseChangeEquiv_left, Over.comp_left, Category.assoc, Category.assoc]
  exact congrArg (fun z => x.left ≫ z) (towerBaseChangeIso_hom_fst F l E G).symm

private theorem existsTower (F l E : Type u) [Field F] [Field l] [Field E]
    [Algebra F l] [Algebra F E] [Algebra l E] [IsScalarTower F l E]
    (G : GroupScheme (Spec (CommRingCat.of F))) :
    ∃ e : baseChanged l E (baseChanged F l G) ≅ baseChanged F E G,
      ∀ x : Lie.AffinePoints (baseChanged l E (baseChanged F l G)) E,
        Lie.affineBaseChangeEquiv F l G E (Lie.affineBaseChangeEquiv l E (baseChanged F l G) E x) =
          Lie.affineBaseChangeEquiv F E G E (x ≫ e.hom.hom.hom) :=
  ⟨towerBaseChangeIso F l E G, towerPoint F l E G⟩

private theorem cancelTower {S : Scheme.{u}} {T M N P : GroupScheme S}
    (a : T ⟶ M) (g : M ≅ N) (e : P ≅ N) :
    (a ≫ (g ≪≫ e.symm).hom) ≫ e.hom = a ≫ g.hom := by
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private theorem point_of_square {S : Scheme.{u}} {T N P : GroupScheme S}
    {U : Over S} {Y : Type*} (a : T ⟶ P) (n : T ⟶ N) (e : P ≅ N)
    (ha : a ≫ e.hom = n) (v : (U ⟶ P.X) → Y) (w : (U ⟶ N.X) → Y)
    (h : ∀ y, v y = w (y ≫ e.hom.hom.hom)) (x : U ⟶ T.X) :
    v (x ≫ a.hom.hom) = w (x ≫ n.hom.hom) := by
  rw [h, Category.assoc, ← Grp.comp_hom_hom, ha]

private theorem labelsAlongTower {F l E : Type u} [Field F] [Field l] [Field E]
    [Algebra F l] [Algebra F E] [Algebra l E] [IsScalarTower F l E]
    [IsGalois l E] [Infinite E]
    {D : BasedDatum.{i,x,y}} {R : Set D.I}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {M : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom M.X.hom]
    (red : IsConnectedReductive (baseChanged F l G))
    {p : SplitPinning M} (L : LeviCoordinates p D R)
    (raw : R → Additive (lieKernel M E))
    (hw : ∀ a : R, raw a ∈ weightSpace p.inclusion (L.weight (D.datum.root a)))
    (hn : ∀ a : R, raw a ≠ 0)
    (f : M ≅ (GroupScheme.baseChange (algebraBaseMap l E)).obj (baseChanged F l G))
    (pt : Lie.AffinePoints p.torus.toGrp E → Lie.AffinePoints G E)
    (he : ∀ x, Lie.affineBaseChangeEquiv F l G E
      (Lie.affineBaseChangeEquiv l E (baseChanged F l G) E
        (x ≫ (p.inclusion ≫ f.hom).hom.hom)) = pt x)
    (hg : ∀ (σ : E ≃ₐ[l] E) x, ∃ z,
      Lie.affineMap G (σ.toAlgHom.restrictScalars F) (pt x) = pt z ∧
      ∀ χ : D.X, σ (Lie.characterValue (L.weight χ) x : E) =
        (Lie.characterValue (L.weight χ) z : E)) :
    ∃ (q : SplitPinning (baseChanged F l G)) (J : LeviCoordinates q D R),
      ∀ t : Lie.AffinePoints q.torus.toGrp l, ∃ x,
        Lie.affineMap G ((Algebra.ofId l E).restrictScalars F)
          (Lie.affineBaseChangeEquiv F l G l (t ≫ q.inclusion.hom.hom)) = pt x ∧
        ∀ χ : D.X, algebraMap l E (Lie.characterValue (J.weight χ) t : l) =
          (Lie.characterValue (L.weight χ) x : E) := by
  obtain ⟨q, J, hJ⟩ := exists_labelledPinning red L raw hw hn f (fun σ x => by
    obtain ⟨z, hz, hχ⟩ := hg σ x
    refine ⟨z, ?_, hχ⟩
    apply (Lie.affineBaseChangeEquiv F l G E).injective
    rw [Lie.affineBaseChangeEquiv_naturality, he, he]
    exact hz)
  refine ⟨q, J, fun t => ?_⟩
  obtain ⟨x, hx, hχ⟩ := hJ t
  refine ⟨x, ?_, hχ⟩
  have h := congrArg (Lie.affineBaseChangeEquiv F l G E) hx
  rw [Lie.affineBaseChangeEquiv_naturality, he] at h
  exact h

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  (C : Chart R P) {l : Type u} [Field l] [Algebra F l]

local notation "K" => SeparableClosure F

section Tower
variable (l) [Algebra l (SeparableClosure F)] [IsScalarTower F l (SeparableClosure F)]

private theorem exists_chartIso :
    ∃ f : (GroupScheme.baseChange (algebraBaseMap F K)).obj C.G ≅
        (GroupScheme.baseChange (algebraBaseMap l K)).obj (baseChanged F l C.G),
      ∀ x : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
        Lie.affineBaseChangeEquiv F l C.G K
          (Lie.affineBaseChangeEquiv l K (baseChanged F l C.G) K
            (x ≫ (C.p.toSplitPinning.inclusion ≫ f.hom).hom.hom)) = C.point x := by
  obtain ⟨e, he⟩ := existsTower F l K C.G
  let g := ((GroupScheme.baseChange (algebraBaseMap F K)).obj C.G).innerIso (sectionOver K C.g)
  obtain ⟨f, hf⟩ : ∃ f : (GroupScheme.baseChange (algebraBaseMap F K)).obj C.G ≅
        (GroupScheme.baseChange (algebraBaseMap l K)).obj (baseChanged F l C.G),
      (C.p.toSplitPinning.inclusion ≫ f.hom) ≫ e.hom = C.torusIncl :=
    ⟨g ≪≫ e.symm, cancelTower C.p.toSplitPinning.inclusion g e⟩
  refine ⟨f, fun x => ?_⟩
  exact (point_of_square (C.p.toSplitPinning.inclusion ≫ f.hom) C.torusIncl e hf
    (fun y => Lie.affineBaseChangeEquiv F l C.G K
      (Lie.affineBaseChangeEquiv l K (baseChanged F l C.G) K y))
    (Lie.affineBaseChangeEquiv F K C.G K) he x).trans (C.point_eq x).symm

end Tower

/-- The Galois rule on character values yields a split pinning over the specified
field whose labelled torus has the chart's geometric points after extension. -/
theorem exists_matchesTorus (j : l →ₐ[F] K)
    (hg : ∀ σ : K ≃ₐ[F] K, (∀ a : l, σ (j a) = j a) →
      ∀ x : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
        ∃ z, σ • C.point x = C.point z ∧ ∀ χ : D.X,
          σ (Lie.characterValue (C.L.weight χ) x : K) = (Lie.characterValue (C.L.weight χ) z : K)) :
    ∃ (q : SplitPinning (baseChanged F l C.G)) (J : LeviCoordinates q D R),
      C.MatchesTorus j J := by
  let : Algebra l K := j.toRingHom.toAlgebra
  let : IsScalarTower F l K := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let : IsGalois l K := IsGalois.tower_top_of_isGalois F l K
  let : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  let : Infinite K := Infinite.of_injective _ (algebraMap F K).injective
  have red : IsConnectedReductive (baseChanged F l C.G) :=
    C.redG.baseChange_fieldPoint (algebraBaseMap F l)
  obtain ⟨f, hf⟩ := C.exists_chartIso l
  exact labelsAlongTower red C.L C.raw C.mem C.nonzero f C.point hf
    (fun σ => hg (σ.restrictScalars F) (fun a => σ.commutes a))

end Chart

/-- A normalized rational chart with the componentwise Galois rule has pinned
Chevalley coordinates agreeing on all toral and root coefficient tuples. -/
theorem facetChevalleyDescent : FacetChevalleyDescentStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w N hp hr hC l _ _ _ _ _ _ _ j hv hrat hg
  obtain ⟨q, L, hm⟩ := C.exists_matchesTorus j hg
  exact Chart.exists_chevalleyLieCoordinates hp hr hC j hv L hm.exists_tangent (hm.exists_root hrat)

end Langlands.Endoscopy.Weighted.Facet
