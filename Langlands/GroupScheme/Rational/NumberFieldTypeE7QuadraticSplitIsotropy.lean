import Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticSplitIsotropy
import Langlands.LinearAlgebra.FiniteCartanExceptionalColumns

/-! # Isotropy of quadratically split type `E₇` over totally complex number fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.LinearAlgebra.FiniteCartanMatrix

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

private def omittedVertices : Finset (Fin 7) := {1, 3, 4, 5, 6}

private def typeA2FaceEquiv : Fin 2 ≃ {a : Fin 7 // a ∉ omittedVertices} :=
  Equiv.ofBijective
    (fun i => if i = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩) (by decide)

private theorem typeA2Face_cartan (a b : Fin 2) :
    CartanMatrix.E 7 (typeA2FaceEquiv a).val (typeA2FaceEquiv b).val =
      CartanMatrix.A 2 a b := by
  fin_cases a <;> fin_cases b <;> decide

/-- A simply connected form of type `E₇` that splits over a quadratic Galois
extension of a totally complex number field has positive split rank. -/
def NumberFieldTotallyComplexTypeE7QuadraticSplitIsotropyStatement : Prop :=
  ∀ (k K : Type u) [Field k] [NumberField k] [Field K] [Algebra k K]
      [FiniteDimensional k K] [IsGalois k K], IsTotallyComplex k → Module.finrank k K = 2 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 7),
        IsSimplyConnected G → (∀ a b, d.cartan a b = CartanMatrix.E 7 (e a) (e b)) →
        HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) →
        ¬ IsAnisotropic G

theorem numberFieldTotallyComplexTypeE7QuadraticSplitIsotropy :
    NumberFieldTotallyComplexTypeE7QuadraticSplitIsotropyStatement.{u} := by
  intro k K _ _ _ _ _ _ hk hK G _ _ d e hsc hcart hsplit hG
  let b := algebraBaseMap k K
  let B := GroupScheme.baseChange b
  let GK := B.obj G
  let φ : K →ₐ[k] SeparableClosure k := IsSepClosed.lift
  let : Algebra K (SeparableClosure k) := φ.toRingHom.toAlgebra
  let : IsScalarTower k K (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  let : LocallyOfFiniteType GK.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom b))
  let : IsAffine GK.X.left := isAffine_of_isAffineHom GK.X.hom
  have hred := hsc.isSemisimple.isConnectedReductive
  let : Smooth G.X.hom := hred.smooth
  have hGK := connectedReductiveFieldExtensionStatement k K G hred
  obtain ⟨T, t, ht, hT⟩ := quadraticSplitMaximalTorus k K hK G hred hsplit
  let TK := (CommGroupScheme.baseChange b).obj T
  let tK : TK.toGrp ⟶ GK := B.map t
  let htK := (maximalTorusBaseChange k K G T t ht.1 ht.2.1).mp ht
  obtain ⟨J, _, P, hP, hP_red⟩ := rootDatumExistence K GK hGK TK hT tK htK
  let base := d.splitMaximalTorusBase hT htK hP
  let p : SplitPinning GK :=
    { isConnectedReductive := hGK
      torus := TK
      inclusion := tK
      isSplitTorus := hT
      isMaximalTorus := htK
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hP_red
      base := base
      pinning := RootPinning.ofSplitMaximalTorus hGK hT tK htK P hP base }
  let v := d.splitMaximalTorusBaseEquiv hT htK hP
  let eK : p.base.support ≃ Fin 7 := v.symm.trans e
  have hcartK (a c : p.base.support) :
      P.pairing a.val c.val = CartanMatrix.E 7 (eK a) (eK c) := by
    obtain ⟨a, rfl⟩ := v.surjective a
    obtain ⟨c, rfl⟩ := v.surjective c
    change P.pairing (v a).val (v c).val =
      CartanMatrix.E 7 (e (v.symm (v a))) (e (v.symm (v c)))
    rw [v.symm_apply_apply, v.symm_apply_apply]
    exact (P.algebraMap_pairingIn ℤ (v a).val (v c).val).symm.trans
      ((d.cartanMatrix_splitMaximalTorusBaseEquiv hT htK hP a c).trans (hcart a c))
  let s : Fin 7 → p.rootIndex := fun a => (eK.symm a).val
  let ν : cocharacterLattice TK := ∑ j ∈ omittedVertices, ∑ a, E7_columnMatrix a j • P.coroot (s a)
  have hν (a : p.base.support) : P.root' a.val ν = if eK a ∈ omittedVertices then 2 else 0 := by
    change P.toLinearMap (P.root a.val) ν = _
    have hc (j : Fin 7) : ∑ c, E7_columnMatrix c j * P.pairing a.val (s c) =
        if eK a = j then 2 else 0 := by
      have h := congrFun (congrFun E7_columnMatrix_mul (eK a)) j
      simpa [s, hcartK, Matrix.mul_apply, Matrix.one_apply, mul_comm, mul_ite] using h
    simp only [ν, map_sum, map_smul, RootPairing.root_coroot_eq_pairing, smul_eq_mul, hc]
    simp [Finset.sum_ite_eq]
  have hνnonneg (a : p.base.support) : 0 ≤ p.rootDatum.root' a.val ν := by
    change 0 ≤ P.root' a.val ν
    rw [hν]
    split <;> decide
  let χ := CommGroupScheme.groupHom ν ≫ tK
  let M := Dynamic.Affine.centralizerScheme χ
  let m := Dynamic.Affine.centralizerHom χ
  let hm := Dynamic.Affine.isRepresentedBy_centralizerHom χ
  obtain ⟨H, h, z, hh, _⟩ :=
    hG.exists_quadratic_cocharacterCentralizer_descent ht.2.1 ht.1 hT hK ν
  let hM := splitTorusCentralizerReductive K GK hGK (Gm _) χ isSplitTorus_gm M m
    ((torusCentralizer_gm_eq_dynamicCentralizer χ).symm ▸ hm)
  let hH := IsConnectedReductive.of_fieldExtension (K := K) (hM.of_iso z)
  let : IsAffineHom H.X.hom := hH.isAffineHom
  let : Smooth H.X.hom := hH.smooth
  obtain ⟨D, j, _, _, hj⟩ := derivedSubgroupRepresentability k H
  let jK := B.map j ≫ z.hom
  have hDK : IsDerivedSubgroup jK := by
    let hjK := hj.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b H)
    refine ⟨hjK.1.comp_iso z, ?_⟩
    dsimp only [jK]
    rw [SubgroupFunctor.range_comp_iso, hjK.2]
    exact derivedSubgroup_comap_iso z.symm
  let : LocallyOfFiniteType (B.obj D).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd D.X.hom b))
  obtain ⟨⟨Q⟩, hscDK⟩ := p.standardLeviDerivedPinning ν hνnonneg m hm jK hDK
  have hscD := (isSimplyConnected_fieldExtension_iff (K := K) D).mp
    (hscDK (isSimplyConnectedFieldExtension k K G hsc))
  let E : Q.pinning.base.support ≃ {a : Fin 7 // a ∉ omittedVertices} :=
    Q.vertices.trans (eK.subtypeEquiv (fun a => by
      change P.root' a.val ν = 0 ↔ _
      rw [hν]
      by_cases ha : eK a ∈ omittedVertices <;> simp [ha]))
  let f : Q.pinning.base.support ≃ Fin 2 := E.trans typeA2FaceEquiv.symm
  have hA (a c : Q.pinning.base.support) :
      Q.pinning.rootDatum.pairing a.val c.val = CartanMatrix.A 2 (f a) (f c) := by
    have hf (x : Q.pinning.base.support) : (typeA2FaceEquiv (f x)).val = eK (Q.vertices x).val :=
      congrArg Subtype.val (typeA2FaceEquiv.apply_symm_apply (E x))
    rw [Q.cartan_eq, hcartK, ← hf a, ← hf c, typeA2Face_cartan]
  have hD : IsAnisotropic D := by
    change splitRank D = 0
    exact nonpos_iff_eq_zero.mp ((splitRank_le_of_isClosedSubgroup (j ≫ h) (hj.1.comp hh)).trans hG.le)
  let : Algebra.IsQuadraticExtension k K := ⟨hK⟩
  obtain ⟨_, ⟨r⟩⟩ := hD.exists_quadratic_typeA_hermitian_presentation hscD Q.pinning (by decide) f hA
  exact r.not_isAnisotropic_of_totallyComplex hk (by decide) hD

end Langlands.GroupScheme
