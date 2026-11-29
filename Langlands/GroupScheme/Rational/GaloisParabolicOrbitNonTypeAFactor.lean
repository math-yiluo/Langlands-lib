import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.Derived.SemisimpleProof
import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.GroupScheme.Rational.AnisotropicGaloisParabolicIntersectionLevi
import Langlands.GroupScheme.Rational.ProperParabolicSimpleRank
import Langlands.GroupScheme.Rational.SubgroupProductGeometry
import Langlands.GroupScheme.Reductive.AbsoluteCartanClassificationStatement
import Langlands.GroupScheme.Reductive.IsogenyRootIndex
import Langlands.GroupScheme.Reductive.PinningNumberingBaseChange
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof
import Langlands.GroupScheme.Reductive.StandardLeviDerivedPinning
import Langlands.GroupScheme.Reductive.TitsComponentFactorProof
import Langlands.GroupScheme.Reductive.TitsIndexExistenceProof
import Langlands.LinearAlgebra.SmallTypeAComponentRootBound

/-! # A non-type-A factor from a large Galois parabolic orbit intersection -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra.SimplyConnectedCartanComponents
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 120000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance finiteTypeBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType G.X.hom›

private theorem nonempty_rootIndexEquiv_of_derived
    {k : Type u} [Field k] {H D : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom D.X.hom]
    [LocallyOfFiniteType D.X.hom] (p : SplitPinning H) (q : SplitPinning D)
    (i : D ⟶ H) (hi : IsDerivedSubgroup i) : Nonempty (q.rootIndex ≃ p.rootIndex) := by
  have hrep : (Dynamic.centralizer
      (CommGroupScheme.groupHom (0 : cocharacterLattice p.torus) ≫ p.inclusion)).IsRepresentedBy
      (𝟙 H) := by
    rw [groupHom_zero_comp_eq_trivialCocharacter, Dynamic.centralizer_trivialCocharacter]
    exact ⟨inferInstance, SubgroupFunctor.range_id H⟩
  obtain ⟨⟨Q⟩, _⟩ := p.standardLeviDerivedPinning 0 (by intro a; simp) (𝟙 H) hrep i hi
  obtain ⟨r⟩ := nonempty_rootDatumEquiv_of_iso q.isConnectedReductive Q.pinning.isConnectedReductive
    q.isSplitTorus Q.pinning.isSplitTorus q.isMaximalTorus Q.pinning.isMaximalTorus (Iso.refl D)
    q.isRootDatum Q.pinning.isRootDatum
  let s : {a : p.rootIndex // p.rootDatum.root' a 0 = 0} ≃ p.rootIndex :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun a => ⟨⟨a, by simp⟩, rfl⟩⟩
  exact ⟨r.indexEquiv.trans (Q.face.indexEquiv.trans s)⟩

private theorem cartanConnected_iff_component_eq {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (d : TitsIndexData H) (a b : d.Vertex) :
    d.CartanConnected a b ↔ component d.pinning.base a = component d.pinning.base b := by
  rw [component, component, Quotient.eq]
  change d.CartanConnected a b ↔ Relation.EqvGen (fun x y : d.Vertex => d.cartan x y ≠ 0) a b
  let : IsEquiv d.Vertex (fun x y => d.CartanConnected x y) :=
    (Relation.EqvGen.is_equivalence (fun x y : d.Vertex => x ≠ y ∧ d.cartan x y ≠ 0)).isEquiv
  exact ⟨Relation.EqvGen.mono (fun _ _ h => h.2) a b,
    Relation.EqvGen.eqvGen_le (fun _ _ h => d.cartanConnected_of_cartan_ne_zero h) a b⟩

/-- There is an anisotropic simply connected absolutely almost-simple group of rank
less than `r`, with a Cartan matrix outside type A, over a finite separable extension. -/
def ExistsAnisotropicNonTypeAGroupBelowRank (k : Type u) [Field k] (r : ℕ) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
    (_ : Algebra.IsSeparable k L)
    (Q : GroupScheme (Spec (CommRingCat.of L))) (_ : IsAffineHom Q.X.hom)
    (_ : LocallyOfFiniteType Q.X.hom) (d : TitsIndexData Q),
      IsSimplyConnected Q ∧ IsAbsolutelyAlmostSimple Q ∧ IsAnisotropic Q ∧ Nat.card d.Vertex < r ∧
      ¬ ∃ n : ℕ, d.HasCartanMatrix (CartanMatrix.A n)

/-- An orbit dimension lower bound greater than `r²` for a proper parabolic of a
split rank-`r` form yields a smaller anisotropic group outside type A. -/
def GaloisParabolicOrbitNonTypeAFactorStatement : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [IsGalois k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsAnisotropic G → IsSemisimple G →
    let GK := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
    haveI : IsAffine GK.X.left := isAffine_of_isAffineHom GK.X.hom
    ∀ (q : SplitPinning GK) (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ GK)
      (hp : IsParabolicSubgroup (Dynamic.Affine.parabolicHom χ)) (r c : ℕ),
      haveI := q.isSplitTorus.isAffineHom
      haveI := hp.isClosedSubgroup.isAffineHom
      r ≤ 8 → Lie.dimension q.torus.toGrp = r →
      Lie.dimension (Dynamic.Affine.parabolicScheme χ) < Lie.dimension GK →
      Lie.dimension GK ≤ Lie.dimension (Dynamic.Affine.parabolicScheme χ) + c →
      r ^ 2 + Module.finrank k K * c < Lie.dimension GK →
      ExistsAnisotropicNonTypeAGroupBelowRank k r

theorem galoisParabolicOrbitNonTypeAFactor : GaloisParabolicOrbitNonTypeAFactorStatement.{u} := by
  classical
  intro k K _ _ _ _ _ _ G _ _ hAni hG
  dsimp only
  intro q χ hp r c hr ht hproper hcodim hlarge
  let B₀ := GroupScheme.baseChange (algebraBaseMap k K)
  let GK := B₀.obj G
  let : IsAffine GK.X.left := isAffine_of_isAffineHom GK.X.hom
  let P := Dynamic.Affine.parabolicScheme χ
  let p : P ⟶ GK := Dynamic.Affine.parabolicHom χ
  obtain ⟨H, j, hj, hH, hdimH, f, hf, _⟩ :=
    hAni.exists_reductive_subgroup_of_parabolic_orbit k K G hG χ hp c hcodim
  let : IsAffineHom H.X.hom := hj.isAffineHom
  let : LocallyOfFiniteType H.X.hom := hj.locallyOfFiniteType
  let : Smooth H.X.hom := hH.smooth
  let : ConnectedSpace H.X.left := hH.connectedSpace
  obtain ⟨A, i, _, _, hi⟩ := derivedSubgroupRepresentability k H
  let : IsAffineHom A.X.hom := hi.1.isAffineHom
  let : LocallyOfFiniteType A.X.hom := hi.1.locallyOfFiniteType
  have hA := derivedSubgroupSemisimple k H A i hH hi
  obtain ⟨d⟩ := titsIndexExistence k A hA
  let s := d.pinning.toSplitPinning
  -- Compare the pinning and the descended intersection over one separable closure.
  let E := SeparableClosure k
  let φ : K →ₐ[k] E := IsSepClosed.lift
  let : Algebra K E := φ.toRingHom.toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  let : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_top (K := k) K
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let b := algebraBaseMap k E
  let b' := algebraBaseMap K E
  let B := GroupScheme.baseChange b
  let B' := GroupScheme.baseChange b'
  let HE := B.obj H
  let qE := q.baseChange (F := E)
  have hHE := connectedReductiveFieldExtensionStatement k E H hH
  let : Smooth HE.X.hom := hHE.smooth
  obtain ⟨T, t, htmax⟩ := maximalTorusExistence E HE
  obtain ⟨pH⟩ := splitPinningExistence E HE hHE T (toriAreSplit_of_isSepClosed E _ htmax.1) t htmax
  let tH := GaloisPointComparison.towerBaseChangeIso k K E H
  let jH := tH.inv ≫ B'.map (B₀.map j)
  have hjH : IsClosedSubgroup jH := ((hj.baseChange (algebraBaseMap k K)).baseChange b').iso_comp tH.symm
  let iE := B.map i
  let jA := iE ≫ jH
  let pE := B'.map p
  have hpE : IsParabolicSubgroup pE :=
    parabolicFieldExtensionStatement K E GK q.isConnectedReductive P p hp
  let : IsAffineHom P.X.hom := hp.isClosedSubgroup.isAffineHom
  let : IsClosedImmersion pE.hom.hom.left := hpE.isClosedSubgroup
  let : Mono pE.hom.hom := Over.mono_of_mono_left _
  have hpEproper : SubgroupFunctor.range pE ≠ ⊤ := by
    let : Smooth GK.X.hom := q.isConnectedReductive.smooth
    let : ConnectedSpace GK.X.left := q.isConnectedReductive.connectedSpace
    let : Smooth P.X.hom := hp.smooth
    let : ConnectedSpace P.X.left := hp.connectedSpace
    intro hfull
    have hrep : (⊤ : SubgroupFunctor (B'.obj GK)).IsRepresentedBy pE := ⟨inferInstance, hfull⟩
    have hid : (⊤ : SubgroupFunctor (B'.obj GK)).IsRepresentedBy (𝟙 (B'.obj GK)) :=
      ⟨inferInstance, SubgroupFunctor.range_id _⟩
    have heq := Lie.dimension_eq_of_iso (hrep.isoOfIsRepresentedBy hid)
    change Lie.dimension (B'.obj P) = Lie.dimension (B'.obj GK) at heq
    rw [SubgroupProductOrbit.lie_dimension_baseChange P b',
      SubgroupProductOrbit.lie_dimension_baseChange GK b'] at heq
    exact (ne_of_lt hproper) heq
  have hjA : IsClosedSubgroup jA := (hi.1.baseChange b).comp hjH
  have hsub : SubgroupFunctor.range jA ≤ SubgroupFunctor.range pE := by
    have hf' : f ≫ p = B₀.map j := hf
    apply SubgroupFunctor.range_le_of_factor (iE ≫ tH.inv ≫ B'.map f)
    simp only [pE, jA, jH, Category.assoc, ← Functor.map_comp, hf']
  let : IsAffineHom q.torus.toGrp.X.hom := q.isSplitTorus.isAffineHom
  let : IsAffineHom qE.torus.toGrp.X.hom := qE.isSplitTorus.isAffineHom
  have htE : Lie.dimension qE.torus.toGrp = r := by
    let : Smooth q.torus.toGrp.X.hom := q.isSplitTorus.smooth
    let : ConnectedSpace q.torus.toGrp.X.left := q.isSplitTorus.isTorus.connectedSpace
    change Lie.dimension (B'.obj q.torus.toGrp) = r
    rw [SubgroupProductOrbit.lie_dimension_baseChange q.torus.toGrp b', ht]
  have hsimple : Nat.card s.base.support < r := by
    rw [← htE]
    exact properParabolicSimpleRank E _ _ _ qE s jA pE hjA hpE hpEproper hsub
  have hnonA : ∃ c : Component s.base, ¬ ∃ (n : ℕ)
      (w : {a : s.base.support // component s.base a = c} ≃ Fin n),
      ∀ a b, s.rootDatum.pairing (w.symm a).val.val (w.symm b).val.val = CartanMatrix.A n a b := by
    by_contra! hall
    let : Finite s.rootIndex := s.finiteRootIndex
    let : s.rootDatum.IsReduced := s.isReduced
    have h7 : Nat.card s.base.support ≤ 7 := by omega
    have hcard := Langlands.LinearAlgebra.card_root_le_of_typeA_components _ s.base h7 hall
    have hiE := hi.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b H)
    obtain ⟨e⟩ := nonempty_rootIndexEquiv_of_derived pH s iE hiE
    let : IsAffineHom pH.torus.toGrp.X.hom := pH.isSplitTorus.isAffineHom
    let : Finite pH.rootIndex := pH.finiteRootIndex
    have htorus := (pH.torusDimension_le_of_closedSubgroup qE jH hjH).1
    rw [htE] at htorus
    have hdim : Lie.dimension HE = Lie.dimension pH.torus.toGrp + Nat.card pH.rootIndex :=
      pH.isRootDatum.finrank_lie_eq_torus_add_card pH.isConnectedReductive
        pH.isSplitTorus pH.isMaximalTorus
    rw [← Nat.card_congr e] at hdim
    have hbound : Lie.dimension HE ≤ r ^ 2 := by
      let a := Nat.card s.base.support
      calc
        Lie.dimension HE ≤ r + a * (a + 1) := by
          rw [hdim]
          exact Nat.add_le_add htorus hcard
        _ ≤ r + a * r := Nat.add_le_add_left (Nat.mul_le_mul_left a hsimple) r
        _ = r * (a + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm r a, Nat.add_comm]
        _ ≤ r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left r hsimple
    rw [show Lie.dimension HE = Lie.dimension H from SubgroupProductOrbit.lie_dimension_baseChange H b]
      at hbound
    omega
  obtain ⟨c, hc⟩ := hnonA
  let a : d.Vertex := Quotient.out c
  have ha : component s.base a = c := Quotient.out_eq c
  let v : d.CartanComponent a ≃ {b : s.base.support // component s.base b = c} :=
    Equiv.subtypeEquivRight fun b => by
      rw [cartanConnected_iff_component_eq, show component d.pinning.base a = c from ha]
      exact eq_comm
  obtain ⟨C⟩ := semisimpleTitsComponentFactor k A d a
  let w := C.vertexEquiv.trans v
  have hAn : IsAnisotropic A := by
    change splitRank A = 0
    exact nonpos_iff_eq_zero.mp ((splitRank_le_of_isClosedSubgroup (i ≫ j) (hi.1.comp hj)).trans hAni.le)
  refine ⟨C.extension, inferInstance, inferInstance, inferInstance, inferInstance,
    C.factor, inferInstance, inferInstance, C.index, C.simplyConnected, C.absolutelyAlmostSimple,
    C.anisotropic hAn, ?_, ?_⟩
  · exact (Nat.card_congr w).le.trans_lt
      ((Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_lt hsimple)
  · rintro ⟨n, u, hu⟩
    apply hc
    refine ⟨n, w.symm.trans u, fun i j => ?_⟩
    change d.cartan (C.vertexEquiv (u.symm i)).val (C.vertexEquiv (u.symm j)).val = _
    rw [C.cartan_eq]
    simpa only [Equiv.apply_symm_apply] using hu (u.symm i) (u.symm j)

end Langlands.GroupScheme
