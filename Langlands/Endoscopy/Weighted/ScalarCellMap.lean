import Langlands.Endoscopy.Weighted.ScalarPinnedCell
import Langlands.Endoscopy.Weighted.ScalarPinning
import Langlands.LinearAlgebra.RootDatumFaceTransport
import Langlands.GroupScheme.Reductive.PinnedBorelBaseChange
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.Lie.WeightGaloisFixedDescent

/-! # The map of pinned cells under scalar extension -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.ScalarPinning

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 260000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 180000

section Extension
variable {k l : Type u} [Field k] [Field l] [Algebra k l]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "b" => algebraBaseMap k l
local notation "G'" => Functor.obj (GroupScheme.baseChange b) G

private theorem extension_bracket [LocallyOfFiniteType G.X.hom]
    (x y : Additive (lieKernel G k)) :
    (Lie.kernelFieldExtension (K := l) G).toAdditive ⁅x,y⁆ =
      ⁅(Lie.kernelFieldExtension (K := l) G).toAdditive x,
        (Lie.kernelFieldExtension (K := l) G).toAdditive y⁆ := by
  let e := Lie.kernelBaseChangeLinearEquiv k l G l
  let m := lieKernelMapLinear G (Algebra.ofId k l)
  change e.symm (m ⁅x, y⁆) = ⁅e.symm (m x), e.symm (m y)⁆
  apply e.injective
  unfold e m
  rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_lie,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Lie.lieKernelMapLinear_lie]

private theorem extension_positive (p : SplitPinning G) (g : Lie.AffinePoints G k)
    (hg : g ∈ kostantUPlus p) :
    ∃ g' ∈ (Dynamic.unipotent (Dynamic.baseChangeCocharacter b p.positiveGm)).carrier
        ((algSpec (CommRingCat.of l)).obj (.op (CommAlgCat.of l l))),
      ∀ x : Additive (lieKernel G k),
        (Lie.kernelFieldExtension (K := l) G).toAdditive (adjoint G k g x) =
          adjoint G' l g' ((Lie.kernelFieldExtension (K := l) G).toAdditive x) := by
  let a := Lie.affineMap G (Algebra.ofId k l) g
  let g' := (Lie.affineBaseChangeEquiv k l G l).symm a
  refine ⟨g', ?_, ?_⟩
  · rw [Dynamic.unipotent_baseChange, SubgroupFunctor.mem_baseChange]
    have he : GroupScheme.baseChangePointsEquiv b G _ g' = (Lie.affineBaseTestIso k l l).hom ≫ a :=
      MulEquiv.apply_symm_apply _ _
    rw [he]
    have ha : a ∈ (Dynamic.unipotent p.positiveGm).carrier _ := by
      unfold a
      rw [Lie.affineMap_apply]
      exact (Dynamic.unipotent p.positiveGm).comp_mem _ hg
    exact (Dynamic.unipotent p.positiveGm).comp_mem _ ha
  · intro x
    change (Lie.kernelBaseChangeLinearEquiv k l G l).symm
        (lieKernelMapLinear G (Algebra.ofId k l) (adjoint G k g x)) =
      adjoint G' l ((Lie.affineBaseChangeEquiv k l G l).symm a)
        ((Lie.kernelBaseChangeLinearEquiv k l G l).symm
          (lieKernelMapLinear G (Algebra.ofId k l) x))
    apply (Lie.kernelBaseChangeLinearEquiv k l G l).injective
    rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_adjoint,
      LinearEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, adjoint_naturality]

variable {H : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom H.X.hom]
  (p : SplitPinning G) (q : SplitPinning H)
  (f : (GroupScheme.baseChange (algebraBaseMap k l)).obj G ⟶ H)
  (t : (CommGroupScheme.baseChange (algebraBaseMap k l)).obj p.torus ≅ q.torus)
  (hs : (GroupScheme.baseChange (algebraBaseMap k l)).map p.inclusion ≫ f =
    CommGroupScheme.groupHom t.hom ≫ q.inclusion)

local notation "m" => MonoidHom.toAdditive (Lie.kernelFieldExtension (K := l) G)

private theorem scheme_one [LocallyOfFiniteType G.X.hom] (x : Additive (lieKernel G k)) :
    Lie.schemeScalarExtension (K := l) G (1 ⊗ₜ[k] x) = m x :=
  Lie.schemeScalarExtension_one_tmul G x

include hs in
private theorem negative_map [LocallyOfFiniteType G.X.hom]
    (a : characterLattice p.torus) (x : Additive (lieKernel G k))
    (hx : x ∈ weightSpace p.inclusion (-a)) :
    Lie.targetMapLinear f l (m x) ∈ weightSpace q.inclusion
      (-characterLattice.congr t (characterLattice.baseChange b p.torus a)) := by
  have h := (schemeScalarExtension_mem_weightSpace_iff (L := l) p.isSplitTorus
    p.inclusion (-a) x).mpr hx
  have hh := lieKernelHomLinear_mem_weightSpace_of_transport t f hs _ h
  rw [Lie.schemeScalarExtension_one_tmul, map_neg, map_neg] at hh
  exact hh

private theorem positive_map
    (hu : Dynamic.unipotent (Dynamic.baseChangeCocharacter b p.positiveGm) ≤
      (Dynamic.unipotent q.positiveGm).comap f)
    (g : Lie.AffinePoints G k) (hg : g ∈ kostantUPlus p) :
    ∃ g' ∈ kostantUPlus q, ∀ x : Additive (lieKernel G k),
      Lie.targetMapLinear f l (m (adjoint G k g x)) =
        adjoint H l g' (Lie.targetMapLinear f l (m x)) := by
  obtain ⟨g', hg', he⟩ := extension_positive (l := l) p g hg
  refine ⟨g' ≫ f.hom.hom, hu _ hg', fun x => ?_⟩
  rw [he, lieKernelHomLinear_adjoint]

private def cellMapOfSquare [LocallyOfFiniteType G.X.hom]
    (square : (GroupScheme.baseChange b).map p.inclusion ≫ f =
      CommGroupScheme.groupHom t.hom ≫ q.inclusion)
    (e : p.base.support ≃ q.base.support)
    (hr : ∀ a, q.rootDatum.root (e a) = characterLattice.congr t
      (characterLattice.baseChange b p.torus (p.rootDatum.root a)))
    (hv : ∀ a, q.pinning.rootVector (e a) = Lie.targetMapLinear f l
      (m (p.pinning.rootVector a)))
    (hu : Dynamic.unipotent (Dynamic.baseChangeCocharacter b p.positiveGm) ≤
      (Dynamic.unipotent q.positiveGm).comap f) : PinnedOrbit.CellMap p q where
  lie := (Lie.targetMapLinear f l).toAddMonoidHom.comp m
  bracket x y := by
    simp only [AddMonoidHom.comp_apply, extension_bracket, LinearMap.toAddMonoidHom_coe,
      Lie.targetMapLinear_lie]
  roots := e
  simple a := (hv a).symm
  negative a x hx := by
    rw [hr]
    exact negative_map p q f t square _ x hx
  positive := positive_map p q f hu

end Extension

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  (K L : Type u) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [Algebra E L] [IsScalarTower F E L] [IsScalarTower F K L]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : GaloisPinningData F E G) [Algebra.IsAlgebraic E L]

local notation "p" => P.toSplitPinning
local notation "q" => GaloisPinningData.toSplitPinning (extend K L P)
local notation "b" => algebraBaseMap E L
local notation "f" => groupIso (E := E) K L G
local notation "t" => torusIso K L P

/-- Extending the lower positive cocharacter and transporting it to the upper
torus preserves the positive root set, regardless of its chosen scale. -/
theorem positive_pairing (a : P.rootIndex) :
    0 < latticePairing (q).torus ((q).rootDatum.root a)
      (cocharacterLattice.congr (t) (cocharacterLattice.baseChange b (p).torus
        (p).positiveCocharacter)) ↔ 0 < latticePairing (q).torus ((q).rootDatum.root a)
          (q).positiveCocharacter := by
  have h : (q).base.IsPos a ↔ (p).base.IsPos a :=
    (LinearAlgebra.RootDatumFaceTransport.isPos_map_iff
      (torusTransportRootDatumEquiv (t) ((p).baseChangeRootDatum (F := L)))
      ((p).baseChangeBase (F := L)) a).trans
      (LinearAlgebra.RootDatumFaceTransport.isPos_map_iff
        ((p).baseChangeRootDatumEquiv (F := L)) (p).base a)
  rw [(q).latticePairing_root_positiveCocharacter_pos_iff, h]
  change 0 < latticePairing _ (characterLattice.congr (t)
    (characterLattice.baseChange b (p).torus ((p).rootDatum.root a))) _ ↔ _
  rw [latticePairing_congr, latticePairing_baseChange, (p).latticePairing_root_positiveCocharacter_pos_iff]

/-- The transported positive unipotent subgroup lies in the upper one. -/
theorem unipotent_le : (Dynamic.unipotent (Dynamic.baseChangeCocharacter b (p).positiveGm)) ≤
    (Dynamic.unipotent (q).positiveGm).comap (f).hom := by
  let z := cocharacterLattice.congr (t) (cocharacterLattice.baseChange b (p).torus
    (p).positiveCocharacter)
  have hz : Dynamic.baseChangeCocharacter b (p).positiveGm ≫ (f).hom =
      CommGroupScheme.groupHom z ≫ (q).inclusion := by
    unfold SplitPinning.positiveGm
    have hs : (GroupScheme.baseChange b).map (p).inclusion ≫ (f).hom =
        CommGroupScheme.groupHom (t).hom ≫ (q).inclusion := square K L P
    rw [Dynamic.baseChangeCocharacter_comp, ← cocharacterLattice.groupHom_baseChange_dynamic,
      Category.assoc, hs]
    exact (Category.assoc _ _ _).symm
  have h := (relativeRootSignInclusions L _ (q).isConnectedReductive (q).torus (q).inclusion
    ((q).isMaximalTorus.isMaximalSplitTorus (q).isSplitTorus) z (q).positiveCocharacter).2
  have hle : Dynamic.unipotent (CommGroupScheme.groupHom z ≫ (q).inclusion) ≤
      Dynamic.unipotent (q).positiveGm := by
    apply h
    intro α hα
    obtain ⟨a, rfl⟩ : ∃ a, (q).rootDatum.root a = α := by
      rw [← Set.mem_range, (q).isRootDatum.2.1]
      exact hα
    exact (positive_pairing K L P a).mp
  rw [← hz] at hle
  intro T g hg
  exact hle T (Dynamic.unipotent_le_comap _ (f).hom T hg)

local notation "GE" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F E)) G

/-- The simple root equivalence viewed on the split pinnings. -/
def splitSimple : (p).base.support ≃ (q).base.support := simple K L P

private theorem mapped_root (a : (p).base.support) :
    (q).rootDatum.root (splitSimple K L P a).val = characterLattice.congr (t)
      (characterLattice.baseChange b (p).torus ((p).rootDatum.root a)) := rfl

private theorem split_vector (a : P.base.support) :
    P.toSplitPinning.pinning.rootVector a = P.pinning.rootVector a := rfl

variable [LocallyOfFiniteType G.X.hom]

private theorem mapped_vector (a : (p).base.support) :
    (q).pinning.rootVector (splitSimple K L P a) = Lie.targetMapLinear (f).hom L
      ((Lie.kernelFieldExtension (K := L) GE).toAdditive ((p).pinning.rootVector a)) := by
  rw [← scheme_one]
  unfold splitSimple
  rw [split_vector, split_vector]
  exact vector K L P a

private def auxMap :=
  cellMapOfSquare (p) (q) (f).hom (t) (square K L P) (splitSimple K L P)
    (mapped_root K L P)

/-- The scalar extension of the pinned Lie algebra in the two splitting fields. -/
def cellMap : PinnedOrbit.CellMap (p) (q) :=
  auxMap K L P (mapped_vector K L P) (unipotent_le K L P)

end Langlands.Endoscopy.Weighted.ScalarPinning
