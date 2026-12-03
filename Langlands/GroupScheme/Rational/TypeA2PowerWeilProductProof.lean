import Langlands.GroupScheme.Rational.TypeA2PowerWeilProduct
import Langlands.GroupScheme.SimplyConnected.DescendedComponentPinning
import Langlands.GroupScheme.Rational.QuasiSplitSplittingReduction

/-! # Weil restriction factors of a simply connected group of absolute type `A₂^J` -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

private theorem cartanConnected_iff_same_block {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {d : TitsIndexData G} {J : Type u} (e : d.Vertex ≃ J × Fin 2)
    (hcartan : ∀ a b,
      ((e a).1 = (e b).1 → d.cartan a b = CartanMatrix.A 2 (e a).2 (e b).2) ∧
        ((e a).1 ≠ (e b).1 → d.cartan a b = 0))
    (a b : d.Vertex) : d.CartanConnected a b ↔ (e a).1 = (e b).1 := by
  constructor
  · intro hab
    induction hab with
    | rel a b h => exact not_not.mp (fun hne => h.2 ((hcartan a b).2 hne))
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro hab
    apply d.cartanConnected_of_cartan_ne_zero
    rw [(hcartan a b).1 hab]
    generalize (e a).2 = i, (e b).2 = j
    fin_cases i <;> fin_cases j <;> decide

private theorem exists_cartanComponent_numbering {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {d : TitsIndexData G} {J : Type u}
    (hd : d.IsTypeA2Power J) (a : d.Vertex) :
    ∃ n : d.CartanComponent a ≃ Fin 2, ∀ b c,
      d.cartan b.val c.val = CartanMatrix.A 2 (n b) (n c) := by
  obtain ⟨e, hcartan⟩ := hd
  let n : d.CartanComponent a ≃ Fin 2 := Equiv.ofBijective (fun b => (e b.val).2) ⟨by
    intro b c h
    have hb := (cartanConnected_iff_same_block e hcartan a b.val).mp b.property
    have hc := (cartanConnected_iff_same_block e hcartan a c.val).mp c.property
    exact Subtype.ext (e.injective (Prod.ext (hb.symm.trans hc) h)), by
    intro i
    refine ⟨⟨e.symm ((e a).1, i), ?_⟩, ?_⟩
    · apply (cartanConnected_iff_same_block e hcartan _ _).mpr
      rw [e.apply_symm_apply]
    · show (e (e.symm ((e a).1, i))).2 = i
      rw [e.apply_symm_apply]⟩
  refine ⟨n, fun b c => (hcartan b.val c.val).1 ?_⟩
  exact ((cartanConnected_iff_same_block e hcartan a b.val).mp b.property).symm.trans
    ((cartanConnected_iff_same_block e hcartan a c.val).mp c.property)

private theorem simpleRoot_factor_surjective {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (D : SimplyConnectedAlmostSimpleProduct G) (hG : IsSemisimple G) (p : SplitPinning G) :
    Function.Surjective (fun a : p.base.support =>
      D.rootDatumFactorIndex hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum a.val) := by
  intro i
  let F := D.factorMaximalTorus hG.isConnectedReductive p.inclusion p.isSplitTorus
    p.isMaximalTorus i
  let hA := (D.isSimplyConnected i).isSemisimple.isConnectedReductive
  let : IsAffineHom (D.factor i).X.hom := hA.isAffineHom
  obtain ⟨K, hK, Q, hQ, hred⟩ :=
    rootDatumExistence k (D.factor i) hA F.torus F.split F.subgroupHom F.isMaximalTorus
  let : Finite K := hK
  let : Q.IsReduced := hred
  obtain ⟨α, hα⟩ := (D.isAlmostSimple i).relativeRoots_nonempty_of_split_maximalTorus
    F.subgroupHom F.split F.isMaximalTorus
  rw [relativeRoots_eq_roots, ← hQ.2.1] at hα
  let : Nonempty K := ⟨hα.choose⟩
  obtain ⟨a, ha⟩ := (F.inducedBase D hG p hQ).support_nonempty
  let v := F.simpleRootIndexEquiv D hG p hQ ⟨a, ha⟩
  exact ⟨v.val, v.property⟩

section Grouping

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (D : SimplyConnectedAlmostSimpleProduct G) {I : Type u} [Finite I]
    (s : I → Set D.Index) (e : (Σ i, s i) ≃ D.Index)

private def groupedFactorsIso (he : ∀ a, e a = a.2.val) :
    G ≅ pi (fun i => D.subproduct (s i)) :=
  D.iso ≪≫ (Pi.whiskerEquiv e (fun a => eqToIso (congrArg D.factor (he a)))).symm ≪≫
    (piPiIso (fun i => s i) (fun _ a => D.factor a.val)).symm

private theorem groupedFactorsIso_hom_π (he : ∀ a, e a = a.2.val) (i : I) :
    (groupedFactorsIso D s e he).hom ≫ Pi.π (fun j => D.subproduct (s j)) i =
      D.subproductProjection (s i) := by
  apply Pi.hom_ext
  intro a
  simp only [groupedFactorsIso, Iso.trans_hom, Iso.symm_hom, piPiIso_inv, Category.assoc,
    Pi.lift_comp_π, Pi.whiskerEquiv, Pi.map'_comp_π, eqToIso.hom,
    SimplyConnectedAlmostSimpleProduct.subproductProjection, piSubsetProjectionHom]
  rw [Pi.π_comp_eqToHom _ (he ⟨i, a⟩)]

private theorem groupedFactorsIso_inclusion (he : ∀ a, e a = a.2.val)
    (hs : Pairwise fun i j => Disjoint (s i) (s j)) (i : I) :
    D.subproductInclusion (s i) ≫ (groupedFactorsIso D s e he).hom =
      piFactorInclusionHom (fun j => D.subproduct (s j)) i := by
  classical
  apply Pi.hom_ext
  intro j
  rw [Category.assoc, groupedFactorsIso_hom_π _ _ _ he]
  by_cases hij : i = j
  · subst j
    rw [D.subproductInclusion_projection, piFactorInclusionHom_π_self]
  · rw [piFactorInclusionHom_π_ne _ _ _ hij]
    apply Pi.hom_ext
    intro a
    have ha : a.val ∉ s i := fun h => Set.disjoint_left.mp (hs hij) h a.property
    simp only [SimplyConnectedAlmostSimpleProduct.subproductInclusion,
      SimplyConnectedAlmostSimpleProduct.subproductProjection, Category.assoc,
      Iso.inv_hom_id_assoc, piSubsetProjectionHom, Pi.lift_comp_π,
      piSubsetInclusionHom, dite_eq_right ha]
    apply Grp.hom_ext
    exact (MonObj.one_comp _).symm

end Grouping

private def descendProductIso {k L : Type u} [Field k] [Field L] [Algebra k L] [IsGalois k L]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {I : Type u} [Finite I] (W : I → GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom (pi W).X.hom]
    (p : (baseChange (algebraBaseMap k L)).obj (pi W) ≅
      (baseChange (algebraBaseMap k L)).obj G)
    (f : ∀ i, W i ⟶ G)
    (hp : ∀ i, (baseChange (algebraBaseMap k L)).map (piFactorInclusionHom W i) ≫ p.hom =
      (baseChange (algebraBaseMap k L)).map (f i)) : pi W ≅ G := by
  apply Descent.GaloisHom.iso p.hom
  intro σ
  let b := algebraBaseMap k L
  let a := galoisBaseMap k L σ
  let B := baseChange b
  let A := baseChange a
  let descent (H : GroupScheme (Spec (CommRingCat.of k))) :=
    (descentBaseChangeIso b a (galoisBaseMap_over k L σ) H).hom
  let U := fun i => B.obj (W i)
  let q := PreservesProduct.iso B W
  let v := A.mapIso q
  apply (cancel_epi v.inv).mp
  apply baseChange_pi_hom_ext U a
  intro i
  have hv : A.map (piFactorInclusionHom U i) ≫ v.inv =
      A.map (B.map (piFactorInclusionHom W i)) := by
    change A.map _ ≫ A.map q.inv = _
    rw [← Functor.map_comp]
    apply congrArg A.map
    apply (cancel_mono q.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (baseChange_piFactorInclusionHom W b i).symm
  have hpi : B.map (piFactorInclusionHom W i) ≫ p.hom = B.map (f i) := hp i
  have hn : A.map (B.map (piFactorInclusionHom W i)) ≫ descent (pi W) =
      descent (W i) ≫ B.map (piFactorInclusionHom W i) :=
    descentBaseChangeIso_naturality b a _ (piFactorInclusionHom W i)
  change A.map (piFactorInclusionHom U i) ≫ (v.inv ≫ A.map p.hom ≫ descent G) =
    A.map (piFactorInclusionHom U i) ≫ (v.inv ≫ descent (pi W) ≫ p.hom)
  simp only [← Category.assoc (A.map (piFactorInclusionHom U i)) v.inv, hv]
  rw [← Category.assoc (A.map (B.map (piFactorInclusionHom W i))) (A.map p.hom),
    ← A.map_comp, hpi,
    ← Category.assoc (A.map (B.map (piFactorInclusionHom W i))) (descent (pi W)),
    hn, Category.assoc, hpi]
  exact descentBaseChangeIso_naturality b a _ (f i)

attribute [local instance] SimplyConnectedAlmostSimpleProduct.factorStabilizerDescent_isAffine
  SimplyConnectedAlmostSimpleProduct.factorStabilizerDescent_locallyOfFiniteType

private theorem exists_factorStabilizer_numbering {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
    [Smooth ((baseChange (algebraBaseMap k (SeparableClosure k))).obj G).X.hom]
    [IsAffineHom ((baseChange (algebraBaseMap k (SeparableClosure k))).obj G).X.hom]
    (D : SimplyConnectedAlmostSimpleProduct
      ((baseChange (algebraBaseMap k (SeparableClosure k))).obj G))
    (hGeom : IsSemisimple ((baseChange (algebraBaseMap k (SeparableClosure k))).obj G))
    (hsc : IsSimplyConnected G) (d : TitsIndexData G) {J : Type u} (hd : d.IsTypeA2Power J)
    (j : D.Index) :
    ∃ F : TitsIndexData (D.factorStabilizerDescent j).1,
      ∃ n : F.Vertex ≃ Fin 2, ∀ a c, F.cartan a c = CartanMatrix.A 2 (n a) (n c) := by
  have hsurj : Function.Surjective (d.geometricFactorIndex D hGeom) :=
    simpleRoot_factor_surjective D hGeom d.pinning.toSplitPinning
  obtain ⟨a, rfl⟩ := hsurj j
  let F := d.descendedComponentPinning D hGeom hsc a
  let hH := (D.isSimplyConnected_factorStabilizerDescent
    (d.geometricFactorIndex D hGeom a)).isSemisimple
  obtain ⟨n, hn⟩ := exists_cartanComponent_numbering hd a
  exact ⟨(F.actualDiagram hH).index, (F.actualVertices hH).trans n,
    fun v w => (F.actual_cartan_eq hH v w).symm.trans (hn _ _)⟩

private theorem nonempty_typeA2WeilProduct_of_numbering {k L : Type u} [Field k] [Field L]
    [Algebra k L] [IsGalois k L] [IsSepClosed L]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
    [Smooth ((baseChange (algebraBaseMap k L)).obj G).X.hom]
    [IsAffineHom ((baseChange (algebraBaseMap k L)).obj G).X.hom]
    (D : SimplyConnectedAlmostSimpleProduct ((baseChange (algebraBaseMap k L)).obj G))
    (hNum : ∀ j : D.Index, ∃ F : TitsIndexData (D.factorStabilizerDescent j).1,
      ∃ n : F.Vertex ≃ Fin 2, ∀ a c, F.cartan a c = CartanMatrix.A 2 (n a) (n c)) :
    Nonempty (TypeA2WeilProduct G) := by
  classical
  let b := algebraBaseMap k L
  let B := baseChange b
  let : MulAction (L ≃ₐ[k] L) D.Index := D.galoisFactorAction
  let I := MulAction.orbitRel.Quotient (L ≃ₐ[k] L) D.Index
  let s (i : I) := D.galoisFactorOrbit i.out
  have hm (j : D.Index) (i : I) : j ∈ s i ↔ (Quotient.mk'' j : I) = i := by
    change j ∈ MulAction.orbit (L ≃ₐ[k] L) i.out ↔ _
    rw [← MulAction.orbitRel.Quotient.orbit_eq_orbit_out i Quotient.out_eq']
    exact MulAction.orbitRel.Quotient.mem_orbit
  have hs : Pairwise fun i j => Disjoint (s i) (s j) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun a ha ha' =>
      hij (((hm a i).mp ha).symm.trans ((hm a j).mp ha')))
  let e : (Σ i, s i) ≃ D.Index :=
    (Equiv.sigmaCongrRight fun i => Equiv.subtypeEquivRight fun j => hm j i).trans
      (Equiv.sigmaFiberEquiv (Quotient.mk'' : D.Index → I))
  let q := groupedFactorsIso D s e (fun _ => rfl)
  let W (i : I) :=
    AffineWeil.groupScheme k (D.factorStabilizerField i.out) (D.factorStabilizerDescent i.out).1
  let v : ∀ i, B.obj (W i) ≅ D.subproduct (s i) := fun i => D.orbitWeilBaseChangeIso i.out
  let p := PreservesProduct.iso B W ≪≫ Pi.mapIso v ≪≫ q.symm
  have hp (i : I) : B.map (piFactorInclusionHom W i) ≫ p.hom =
      B.map (D.orbitWeilInclusion i.out) := by
    have hb : B.map (piFactorInclusionHom W i) ≫ (PreservesProduct.iso B W).hom =
        piFactorInclusionHom (fun j => B.obj (W j)) i :=
      baseChange_piFactorInclusionHom W b i
    have hq : piFactorInclusionHom (fun j => D.subproduct (s j)) i ≫ q.inv =
        D.subproductInclusion (s i) := by
      apply (cancel_mono q.hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (groupedFactorsIso_inclusion D s e (fun _ => rfl) hs i).symm
    have hi : B.map (D.orbitWeilInclusion i.out) =
        (D.stabilizerEmbeddingProductIso i.out).hom ≫ D.embeddingConjugateOrbitInclusion i.out :=
      D.orbitWeilInclusion_baseChange i.out
    simp only [p, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc (B.map (piFactorInclusionHom W i)) (PreservesProduct.iso B W).hom,
      hb, piFactorInclusionHom_mapIso_assoc (fun j => B.obj (W j)) v i, hq, hi]
    simp only [v, s, SimplyConnectedAlmostSimpleProduct.orbitWeilBaseChangeIso,
      SimplyConnectedAlmostSimpleProduct.embeddingConjugateOrbitInclusion, Iso.trans_hom,
      Category.assoc]
  let : IsAffineHom (pi W).X.hom :=
    prop_pi_hom @IsAffineHom W (fun i => isAffineHom_of_isAffine (W i).X.hom)
  choose d' n' hn' using hNum
  exact ⟨{
    Index := I
    field := fun i => D.factorStabilizerField i.out
    factor := fun i => (D.factorStabilizerDescent i.out).1
    isAffineHom := fun i =>
      (D.isSimplyConnected_factorStabilizerDescent i.out).isSemisimple.isConnectedReductive.isAffineHom
    isAffine := fun i => D.factorStabilizerDescent_isAffine i.out
    locallyFiniteType := fun i => D.factorStabilizerDescent_locallyOfFiniteType i.out
    simplyConnected := fun i => D.isSimplyConnected_factorStabilizerDescent i.out
    absolutelyAlmostSimple := fun i =>
      D.isAbsolutelyAlmostSimple_factorStabilizerDescent_of_isSepClosed i.out
    index := fun i => d' i.out
    numbering := fun i => n' i.out
    cartan_eq := fun i => hn' i.out
    iso := (descendProductIso W p (fun i => D.orbitWeilInclusion i.out) hp).symm }⟩

/-- Group the actual geometric factors by Galois orbit and descend the product
of their stabilizer-field models, with an actual `A₂` index for every factor. -/
theorem simplyConnectedTypeA2PowerWeilProduct : SimplyConnectedTypeA2PowerWeilProductStatement.{u} := by
  intro k _ G _ _ hsc d J hd
  classical
  let L := SeparableClosure k
  let b := algebraBaseMap k L
  let B := baseChange b
  have hscL : IsSimplyConnected (B.obj G) := isSimplyConnectedFieldExtension k L G hsc
  let : Smooth G.X.hom := hsc.isSemisimple.isConnectedReductive.smooth
  let : Smooth (B.obj G).X.hom := hscL.isSemisimple.isConnectedReductive.smooth
  let : IsAffineHom (B.obj G).X.hom := hscL.isSemisimple.isConnectedReductive.isAffineHom
  let D := hscL.almostSimpleProduct
  let hGeom := hscL.isSemisimple
  exact nonempty_typeA2WeilProduct_of_numbering (k := k) (L := L) (G := G) D
    (exists_factorStabilizer_numbering D hGeom hsc d hd)

end Langlands.GroupScheme
