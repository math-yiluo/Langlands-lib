import Langlands.Ngo.Local.ArcCentre
import Langlands.Ngo.Local.PinnedCentrePointsProof
import Langlands.Ngo.Local.CentralReductionProof
import Langlands.Ngo.Local.WeilCentreProof
import Langlands.Ngo.CameralComparisonCenter
import Langlands.GroupScheme.Reductive.CenterExistenceProof
import Langlands.GroupScheme.Loop.NormalizedLoopsProof

/-! # Constant characters of the regular centralizer on the disc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.GroupScheme.Loop Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj Langlands.GroupScheme.HenselianComponents TensorProduct
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Local
open Langlands.Endoscopy.ConnectedCentreDatum AffineWeil.BaseChange

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem constant_projection {K R : Type u} [Field K] [CommRing R]
    {G Z : GroupScheme (Spec (CommRingCat.of K))}
    {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of K)) (a : Spec (CommRingCat.of R) ⟶ C)
    {J : GroupScheme C} (z : Z ⟶ G) (f : (baseChange p).obj Z ⟶ J)
    (i : J ⟶ (baseChange p).obj G) (hf : f ≫ i = (baseChange p).map z)
    (s : rationalPoints Z) :
    ((constantSection p a f s).left ≫ pullback.fst J.X.hom a) ≫ i.hom.hom.left ≫
      pullback.fst G.X.hom p = (a ≫ p) ≫ s.left ≫ z.hom.hom.left := by
  have hc : constantSection p a f s =
      baseChangeSectionHom a J (baseChangeSectionHom p Z s ≫ f.hom.hom) :=
    (baseChangeSectionHom_naturality a f (baseChangeSectionHom p Z s)).symm
  have hi : (baseChangeSectionHom p Z s ≫ f.hom.hom) ≫ i.hom.hom =
      baseChangeSectionHom p G (s ≫ z.hom.hom) := by
    rw [Category.assoc, baseChangeSectionHom_naturality]
    exact congrArg (fun g => baseChangeSectionHom p Z s ≫ g.hom.hom) hf
  rw [hc, baseChangeSectionHom_fst, Category.assoc, ← Category.assoc _ i.hom.hom.left,
    ← Over.comp_left, hi, baseChangeSectionHom_fst, Over.comp_left, Category.assoc]

private theorem scalar_composite {K B R : Type u} [Field K] [CommRing B] [CommRing R]
    [Algebra K B] [Algebra B R] [Algebra K R] [IsScalarTower K B R] :
    Spec.algebraMap B R ≫ Spec.algebraMap K B = Spec.algebraMap K R := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (IsScalarTower.algebraMap_eq K B R).symm

section
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {K : Type u} [Field K] {G Z : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
  {χ : Lie.vectorScheme G ⟶ toralBase K p.rootDatum}
  {ε : toralBase K p.rootDatum ⟶ Lie.vectorScheme G}
  {j : affinePointFunctor (regularCentralizer b ε) ⟶ Cameral.fixed K p.rootDatum}
local notation "B" => toralInvariants K p.rootDatum
local notation "T" => toralAlgebra K (characterLattice p.torus)
local notation "C" => toralBase K p.rootDatum
local notation "J" => regularCentralizer b ε
local notation "O" => CommAlgCat.of (CommRingCat.of (PowerSeries K)) (PowerSeries K)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem integral_character (hg : GoodCharacteristic K p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) (hj : Cameral.IsComparison p b ε j)
    (z : Z ⟶ G) (hz : IsSchemeTheoreticCenter z)
    (f : (baseChange (C).hom).obj Z ⟶ J)
    (hf : f ≫ regularCentralizerInclusion b ε = (baseChange (C).hom).map z)
    (s : rationalPoints Z) (t : Lie.AffinePoints p.torus.toGrp K)
    (ht : t ≫ p.inclusion.hom.hom = rationalPointEquiv K Z.X s ≫ z.hom.hom)
    (a : B →ₐ[K] PowerSeries K) :
    letI := a.toRingHom.toAlgebra
    let A := Spec.algebraMap B (PowerSeries K)
    let H := (baseChange A).obj J
    let l := FixedWeil.baseComparison (PowerSeries K) (toralInvariantAction K p.rootDatum)
      (characterAction p.rootDatum) j
    let x := rationalPointEquiv (PowerSeries K) H.X (constantSection (C).hom A f s)
    ∀ m : characterLattice p.torus, ((l.app O x).val (.ofAdd m) : cameralAlgebra a ⊗[PowerSeries K] PowerSeries K) =
      1 ⊗ₜ[PowerSeries K] algebraMap K (PowerSeries K) (SplitCharacterPoint.value m t) := by
  let _ := a.toRingHom.toAlgebra
  intro A H l x m
  have : IsScalarTower K B (PowerSeries K) := IsScalarTower.of_algebraMap_eq fun k => (a.commutes k).symm
  let t' := Lie.affineMap p.torus.toGrp (Algebra.ofId K (PowerSeries K)) t
  have htc : t' ≫ p.inclusion.hom.hom ∈ (center G).carrier _ := by
    have he : t ≫ p.inclusion.hom.hom ∈ (center G).carrier _ := by
      rw [ht, ← hz.2]
      exact ⟨rationalPointEquiv K Z.X s, rfl⟩
    unfold t'
    rw [Lie.affineMap_apply, Category.assoc]
    exact (center G).comp_mem _ he
  let x' := (AffinePointComparison.scalarIso (PowerSeries K) J).hom.app O x
  have hproj : (x' ≫ (regularCentralizerInclusion b ε).hom.hom).left ≫
      pullback.fst G.X.hom (C).hom = (t' ≫ p.inclusion.hom.hom).left := by
    unfold x' x t'
    rw [Over.comp_left, AffinePointComparison.scalarIso_left, rationalPointEquiv_left,
      Category.assoc, constant_projection (C).hom A z f _ hf s,
      Lie.affineMap_apply, Category.assoc _ t, ht, Over.comp_left, Over.comp_left,
      rationalPointEquiv_left]
    exact congrArg (fun d => d ≫ s.left ≫ z.hom.hom.left)
      (@scalar_composite K B (PowerSeries K) _ _ _ _ _ _ _)
  have he := hj.center hg hb hχ hε (A := PowerSeries K) x' t' htc hproj m
  let d := tensorEquiv B T (PowerSeries K) O
  change d.symm ((j.app _ x').val (.ofAdd m) : T ⊗[B] PowerSeries K) = _
  apply d.symm_apply_eq.mpr
  rw [he]
  unfold d t'
  rw [SplitCharacterPoint.value_affineMap]
  change _ = tensorEquiv B T (PowerSeries K) O
    (((1 : PowerSeries K) ⊗ₜ[B] (1 : T)) ⊗ₜ[PowerSeries K] _)
  rw [tensorEquiv_tmul, map_one, one_mul]
  rfl

end

private theorem residue_composite (K : Type u) [Field K] :
    letI := discResidue K
    Spec.algebraMap (PowerSeries K) K ≫ Spec.algebraMap K (PowerSeries K) = 𝟙 _ := by
  let _ := discResidue K
  have : IsScalarTower K (PowerSeries K) K :=
    IsScalarTower.of_algebraMap_eq fun x => (PowerSeries.constantCoeff_C x).symm
  exact (scalar_composite (K := K) (B := PowerSeries K) (R := K)).trans (Spec.map_id _)

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem arcCentre : ArcCentreStatement.{u} := by
  intro hcomp K _ _ G _ p hg b hb χ hχ ε hε j hj a hfin D C A H l hA hS hAH hgen F
  let _ := a.toRingHom.toAlgebra
  have : IsScalarTower K (toralInvariants K p.rootDatum) (PowerSeries K) :=
    IsScalarTower.of_algebraMap_eq fun k => (a.commutes k).symm
  have hl := (normalizedLoops (cameralAction a) (characterAction p.rootDatum) H l hgen).2.1
  have hZ := schemeTheoreticCenterExistence K G p.isConnectedReductive
  let Z := hZ.choose
  let z := hZ.choose_spec.choose
  have hz := hZ.choose_spec.choose_spec
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : IsClosedImmersion z.hom.hom.left := hz.1
  have : LocallyOfFiniteType Z.X.hom := by
    rw [← Over.w z.hom.hom]
    infer_instance
  let hk := (hcomp p hg b hb χ hχ ε hε).choose
  have hc := (hcomp p hg b hb χ hχ ε hε).choose_spec z hz
  let f := centerToRegularCentralizer b ε z hz hk
  have hf : f ≫ regularCentralizerInclusion b ε = (baseChange C.hom).map z := hc.1
  let s := (pinnedCentrePoints p z hz).choose
  have hs := (pinnedCentrePoints p z hz).choose_spec.1
  let _ := discResidue K
  refine ⟨hk, Z, z, hz, s, hs, ?_, ?_⟩
  · let r := Spec.algebraMap (PowerSeries K) K
    have hu : (r ≫ A) ≫ C.hom = 𝟙 _ := by
      refine (Category.assoc r A C.hom).trans ?_
      exact (congrArg (fun d => r ≫ d)
        (scalar_composite (K := K) (B := toralInvariants K p.rootDatum)
          (R := PowerSeries K))).trans (residue_composite K)
    let w : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ C :=
      Over.homMk (r ≫ A) (hu.trans (Spec.map_id _).symm)
    have hw := (hc.2.2 K w).2.1
    exact (@centralReduction K (PowerSeries K) _ _ _ _ _ C.hom A (r ≫ A) rfl hu Z _
      (regularCentralizer b ε) hS hAH f hw).comp hs.surjective
  · intro ψ
    have hp := (pinnedCentrePoints p z hz).choose_spec.2 ψ
    let t := hp.choose
    have ht := hp.choose_spec.1
    have hv := hp.choose_spec.2
    let O := CommAlgCat.of (CommRingCat.of (PowerSeries K)) (PowerSeries K)
    let ψ' := (Units.map (algebraMap K (PowerSeries K)).toMonoidHom).comp ψ
    let r := CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
      (Algebra.ofId (PowerSeries K) (LaurentSeries K))
    let v := constantSection C.hom A f (s ψ)
    have he : l.app O (rationalPointEquiv (PowerSeries K) H.X v) =
        weilCentre D (cameralAction a) O ψ' := by
      apply Subtype.ext
      apply MonoidHom.ext
      intro m
      apply Units.ext
      exact (integral_character hg hb hχ hε hj z hz f hf (s ψ) t ht a m.toAdd).trans
        (congrArg (fun w : Kˣ => (1 : cameralAlgebra a) ⊗ₜ[PowerSeries K]
          algebraMap K (PowerSeries K) w.val) (hv m.toAdd))
    refine (hl v).trans ((congrArg (FixedWeil.map (cameralAction a)
      (characterAction p.rootDatum) r) he).trans ?_)
    refine (weilCentre_natural D (cameralAction a) r ψ').trans ?_
    apply congrArg (weilCentre D (cameralAction a) F)
    apply MonoidHom.ext
    intro m
    apply Units.ext
    exact (PowerSeries.coe_C (ψ m).val).trans (LaurentSeries.algebraMap_apply K _).symm

end Langlands.Ngo.Local
