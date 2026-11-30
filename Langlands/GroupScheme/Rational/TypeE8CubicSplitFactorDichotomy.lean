import Langlands.GroupScheme.Rational.AnisotropicTorusCompactness
import Langlands.GroupScheme.Rational.SubgroupProductGeometry
import Langlands.GroupScheme.Rational.TypeD5ClosedSubgroupRank
import Langlands.GroupScheme.Rational.TypeE8CubicSplitLargeSubgroup
import Langlands.GroupScheme.Reductive.AbsoluteCartanClassificationStatement
import Langlands.GroupScheme.Reductive.PinningNumberingBaseChange
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof
import Langlands.GroupScheme.Reductive.TitsComponentFactorProof
import Langlands.GroupScheme.Reductive.TitsIndexExistenceProof
import Langlands.LinearAlgebra.E7Casimir
import Langlands.LinearAlgebra.SmallTypeAComponentRootBound

/-! # Cartan components of the cubic parabolic intersection in type E₈ -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra.SimplyConnectedCartanComponents

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 100000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private local instance finiteTypeBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType G.X.hom›

/-- A reduced finite root datum whose base is numbered with the `E₇` Cartan matrix has
`126` roots. -/
private theorem card_rootIndex_of_typeE7 {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Finite ι] (P : RootDatum ι M N) [P.IsReduced] (b : P.Base) (e : b.support ≃ Fin 7)
    (hE : ∀ i j, P.pairing (e.symm i).val (e.symm j).val = CartanMatrix.E 7 i j) :
    Nat.card ι = 126 := by
  classical
  let a : Fin 7 → ι := fun i => (e.symm i).val
  choose φ hφ _ using E7Casimir.exists_index (P := P) (s := a) hE
  have hlin : LinearIndependent ℤ fun i => P.root (a i) :=
    b.linearIndepOn_root.comp e.symm (fun _ _ h => e.symm.injective h)
  have hinj : Function.Injective φ := by
    intro r s h
    apply E7Casimir.rootCoeff_injective
    funext i
    have hroot := congrArg P.root h
    rw [hφ, hφ] at hroot
    exact Fintype.linearIndependent_iffₛ.mp hlin _ _ hroot i
  have hsurj : Function.Surjective φ := by
    intro r
    have hsupp (i : ι) (hi : i ∈ b.support) : ∃ j, a j = i :=
      ⟨e ⟨i, hi⟩, congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)⟩
    obtain ⟨j, hj, -⟩ := E7Casimir.exists_rootCoeff hE b hsupp r
    exact ⟨j, P.root.injective (by rw [hφ, hj])⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fin]

private theorem nonempty_rootIndexEquiv_of_derived
    {k : Type u} [Field k] {H A : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom A.X.hom]
    [LocallyOfFiniteType A.X.hom] (p : SplitPinning H) (s : SplitPinning A)
    (i : A ⟶ H) (hi : IsDerivedSubgroup i) : Nonempty (s.rootIndex ≃ p.rootIndex) := by
  have hrep : (Dynamic.centralizer
      (CommGroupScheme.groupHom (0 : cocharacterLattice p.torus) ≫ p.inclusion)).IsRepresentedBy
      (𝟙 H) := by
    rw [groupHom_zero_comp_eq_trivialCocharacter, Dynamic.centralizer_trivialCocharacter]
    exact ⟨inferInstance, SubgroupFunctor.range_id H⟩
  obtain ⟨⟨Q⟩, _⟩ := p.standardLeviDerivedPinning 0 (by intro a; simp) (𝟙 H) hrep i hi
  obtain ⟨r⟩ := nonempty_rootDatumEquiv_of_iso s.isConnectedReductive Q.pinning.isConnectedReductive
    s.isSplitTorus Q.pinning.isSplitTorus s.isMaximalTorus Q.pinning.isMaximalTorus (Iso.refl A)
    s.isRootDatum Q.pinning.isRootDatum
  let allRoots : {a : p.rootIndex // p.rootDatum.root' a 0 = 0} ≃ p.rootIndex :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun a => ⟨⟨a, by simp⟩, rfl⟩⟩
  exact ⟨r.indexEquiv.trans (Q.face.indexEquiv.trans allRoots)⟩

private theorem cartanConnected_iff_component_eq {k : Type u} [Field k]
    {A : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom A.X.hom] [LocallyOfFiniteType A.X.hom]
    (d : TitsIndexData A) (a b : d.Vertex) :
    d.CartanConnected a b ↔ component d.pinning.base a = component d.pinning.base b := by
  rw [component, component, Quotient.eq]
  change d.CartanConnected a b ↔ Relation.EqvGen (fun x y : d.Vertex => d.cartan x y ≠ 0) a b
  let : IsEquiv d.Vertex (fun x y => d.CartanConnected x y) :=
    (Relation.EqvGen.is_equivalence (fun x y : d.Vertex => x ≠ y ∧ d.cartan x y ≠ 0)).isEquiv
  exact ⟨Relation.EqvGen.mono (fun _ _ h => h.2) a b,
    Relation.EqvGen.eqvGen_le (fun _ _ h => d.cartanConnected_of_cartan_ne_zero h) a b⟩

/-- In the cubic splitting argument for anisotropic E₈, the reductive intersection
produces a simply connected anisotropic factor of rank at most seven outside A
and E₇, or its derived group has dimension at least 133 and embeds over the
cubic field into the split simply connected E₇ derived Levi. -/
def TypeE8CubicSplitFactorDichotomyStatement : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [IsGalois k K], Module.finrank k K = 3 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom], IsAnisotropic G → IsSimplyConnected G →
    let B := GroupScheme.baseChange (algebraBaseMap k K)
    ∀ (p : SplitPinning (B.obj G)) (e : p.base.support ≃ Fin 8),
      (∀ a b, p.rootDatum.pairing a.val b.val = CartanMatrix.E 8 (e a) (e b)) →
      (∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
        (_ : Algebra.IsSeparable k L)
        (Q : GroupScheme (Spec (CommRingCat.of L))) (_ : IsAffineHom Q.X.hom)
        (_ : LocallyOfFiniteType Q.X.hom) (dQ : TitsIndexData Q),
          IsSimplyConnected Q ∧ IsAbsolutelyAlmostSimple Q ∧ IsAnisotropic Q ∧
          Nat.card dQ.Vertex ≤ 7 ∧ (¬ ∃ n : ℕ, dQ.HasCartanMatrix (CartanMatrix.A n)) ∧
          ¬ dQ.HasCartanMatrix (CartanMatrix.E 7)) ∨
      (∃ (A : GroupScheme (Spec (CommRingCat.of k))) (i : A ⟶ G) (hi : IsClosedSubgroup i),
        haveI := hi.isAffineHom
        IsSemisimple A ∧ IsAnisotropic A ∧ 133 ≤ Lie.dimension A ∧
        ∃ (D : GroupScheme (Spec (CommRingCat.of K))) (_ : IsAffineHom D.X.hom)
          (l : B.obj A ⟶ D),
          IsClosedSubgroup l ∧ IsSimplyConnected D ∧ Lie.dimension D = 133 ∧
          ∃ (q : SplitPinning D) (f : q.base.support ≃ Fin 7),
            ∀ a b, q.rootDatum.pairing a.val b.val = CartanMatrix.E 7 (f a) (f b))

theorem typeE8CubicSplitFactorDichotomy : TypeE8CubicSplitFactorDichotomyStatement.{u} := by
  classical
  intro k K _ _ _ _ _ _ hK G _ _ hG hsc B₀ p e hE
  obtain ⟨H, j, hj, hH, hdimH, A, i, hi, D, hDaff, l, hl, hA, hscD, hdimD, q, f, hD⟩ :=
    hG.exists_typeE8_cubicSplit_largeSubgroup hsc hK p e hE
  let : IsAffineHom H.X.hom := hj.isAffineHom
  let : LocallyOfFiniteType H.X.hom := hj.locallyOfFiniteType
  let : Smooth H.X.hom := hH.smooth
  let : ConnectedSpace H.X.left := hH.connectedSpace
  let : IsAffineHom A.X.hom := hi.1.isAffineHom
  let : LocallyOfFiniteType A.X.hom := hi.1.locallyOfFiniteType
  let : IsAffineHom D.X.hom := hDaff
  let : Smooth D.X.hom := q.isConnectedReductive.smooth
  let E := SeparableClosure k
  let φ : K →ₐ[k] E := IsSepClosed.lift
  let : Algebra K E := φ.toRingHom.toAlgebra
  let : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  let : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.tower_top (K := k) K
  let b := algebraBaseMap k E
  let b' := algebraBaseMap K E
  let B := GroupScheme.baseChange b
  let B' := GroupScheme.baseChange b'
  let HE := B.obj H
  have hHE := connectedReductiveFieldExtensionStatement k E H hH
  let : Smooth HE.X.hom := hHE.smooth
  obtain ⟨T, t, ht⟩ := maximalTorusExistence E HE
  obtain ⟨pH⟩ := splitPinningExistence E HE hHE T (toriAreSplit_of_isSepClosed E _ ht.1) t ht
  obtain ⟨d⟩ := titsIndexExistence k A hA
  let s := d.pinning.toSplitPinning
  let g := p.baseChange (F := E)
  let qE := q.baseChange (F := E)
  let tG := GaloisPointComparison.towerBaseChangeIso k K E G
  let tA := GaloisPointComparison.towerBaseChangeIso k K E A
  let jE := B.map j ≫ tG.inv
  let lE := tA.inv ≫ B'.map l
  have hjE : IsClosedSubgroup jE := (hj.baseChange b).comp_iso tG.symm
  have hlE : IsClosedSubgroup lE := (hl.baseChange b').iso_comp tA.symm
  have hiE := hi.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b H)
  let : IsAffineHom s.torus.toGrp.X.hom := s.isSplitTorus.isAffineHom
  let : IsAffineHom qE.torus.toGrp.X.hom := qE.isSplitTorus.isAffineHom
  let : IsAffineHom pH.torus.toGrp.X.hom := pH.isSplitTorus.isAffineHom
  let : IsAffineHom g.torus.toGrp.X.hom := g.isSplitTorus.isAffineHom
  let : Finite s.rootIndex := s.finiteRootIndex
  let : Finite pH.rootIndex := pH.finiteRootIndex
  let : s.rootDatum.IsReduced := s.isReduced
  have hrank : Nat.card s.base.support ≤ 7 := by
    have hq : Lie.dimension qE.torus.toGrp = 7 := by
      rw [qE.torusDimension_eq_card_base_of_isSimplyConnected
        (isSimplyConnectedFieldExtension K E D hscD),
        Nat.card_congr (q.baseChangeNumbering (L := E) f), Nat.card_fin]
    exact s.card_base_le_torusDimension.trans (hq ▸ (s.torusDimension_le_of_closedSubgroup qE lE hlE).1)
  have hnonA : ∃ c : Component s.base, ¬ ∃ (n : ℕ)
      (v : {a : s.base.support // component s.base a = c} ≃ Fin n),
      ∀ a b, s.rootDatum.pairing (v.symm a).val.val (v.symm b).val.val = CartanMatrix.A n a b := by
    by_contra! hall
    have hgt : Lie.dimension g.torus.toGrp = 8 := by
      rw [g.torusDimension_eq_card_base_of_isSimplyConnected (isSimplyConnectedFieldExtension K E _
          (isSimplyConnectedFieldExtension k K G hsc)),
        Nat.card_congr (p.baseChangeNumbering (L := E) e), Nat.card_fin]
    have htorus := (pH.torusDimension_le_of_closedSubgroup g jE hjE).1
    rw [hgt] at htorus
    have hcard := Langlands.LinearAlgebra.card_root_le_of_typeA_components _ s.base hrank hall
    have hroots : Nat.card s.rootIndex ≤ 56 := hcard.trans
      (Nat.mul_le_mul hrank (Nat.succ_le_succ hrank))
    obtain ⟨r⟩ := nonempty_rootIndexEquiv_of_derived pH s (B.map i) hiE
    have hdim : Lie.dimension HE = Lie.dimension pH.torus.toGrp + Nat.card pH.rootIndex :=
      pH.isRootDatum.finrank_lie_eq_torus_add_card pH.isConnectedReductive
        pH.isSplitTorus pH.isMaximalTorus
    rw [← Nat.card_congr r, SubgroupProductOrbit.lie_dimension_baseChange H b] at hdim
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
  have hAni : IsAnisotropic A := hG.of_isClosedSubgroup (hi.1.comp hj)
  have hcom : Nat.card {b : s.base.support // component s.base b = c} ≤ Nat.card s.base.support :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  by_cases he : C.index.HasCartanMatrix (CartanMatrix.E 7)
  · obtain ⟨u, hu⟩ := he
    have hcc : Nat.card {b : s.base.support // component s.base b = c} = 7 :=
      (Nat.card_congr (w.symm.trans u)).trans (Nat.card_fin 7)
    let cover : {b : s.base.support // component s.base b = c} ≃ s.base.support :=
      Equiv.ofBijective Subtype.val ((Nat.bijective_iff_injective_and_card Subtype.val).mpr
        ⟨Subtype.val_injective, by omega⟩)
    let numbering : s.base.support ≃ Fin 7 := cover.symm.trans (w.symm.trans u)
    have hpair (a b : Fin 7) :
        s.rootDatum.pairing (numbering.symm a).val (numbering.symm b).val = CartanMatrix.E 7 a b := by
      change d.cartan (C.vertexEquiv (u.symm a)).val (C.vertexEquiv (u.symm b)).val = _
      rw [C.cartan_eq]
      simpa only [Equiv.apply_symm_apply] using hu (u.symm a) (u.symm b)
    have hroots : Nat.card s.rootIndex = 126 :=
      card_rootIndex_of_typeE7 s.rootDatum s.base numbering hpair
    have htorus : 7 ≤ Lie.dimension s.torus.toGrp := by
      have h := s.card_base_le_torusDimension
      rwa [Nat.card_congr numbering, Nat.card_fin] at h
    have hdim : Lie.dimension (B.obj A) = Lie.dimension s.torus.toGrp + Nat.card s.rootIndex :=
      s.isRootDatum.finrank_lie_eq_torus_add_card s.isConnectedReductive s.isSplitTorus s.isMaximalTorus
    let : Smooth A.X.hom := hA.isConnectedReductive.smooth
    let : ConnectedSpace A.X.left := hA.isConnectedReductive.connectedSpace
    rw [SubgroupProductOrbit.lie_dimension_baseChange A b] at hdim
    exact Or.inr ⟨A, i ≫ j, hi.1.comp hj, hA, hAni, by omega, D, hDaff, l, hl, hscD, hdimD, q, f, hD⟩
  · refine Or.inl ⟨C.extension, inferInstance, inferInstance, inferInstance, inferInstance,
      C.factor, inferInstance, inferInstance, C.index, C.simplyConnected, C.absolutelyAlmostSimple,
      C.anisotropic hAni, (Nat.card_congr w).le.trans (hcom.trans hrank), ?_, he⟩
    rintro ⟨n, u, hu⟩
    apply hc
    refine ⟨n, w.symm.trans u, fun a b => ?_⟩
    change d.cartan (C.vertexEquiv (u.symm a)).val (C.vertexEquiv (u.symm b)).val = _
    rw [C.cartan_eq]
    simpa only [Equiv.apply_symm_apply] using hu (u.symm a) (u.symm b)

end Langlands.GroupScheme
