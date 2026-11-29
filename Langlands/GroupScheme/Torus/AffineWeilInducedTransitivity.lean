import Langlands.GroupScheme.AffineWeilRestrictionMaps
import Langlands.GroupScheme.CorepresentedComultiplication
import Langlands.GroupScheme.Torus.WeilRestrictionCommutative
import Langlands.GroupScheme.Torus.WeilRestrictionProductCharacters
import Langlands.GroupScheme.Torus.InducedProducts
import Langlands.GroupScheme.Torus.InducedWeilDecompositionProof

/-! # Transitivity of Weil restriction for the multiplicative group -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.AffineWeil.WeilGmTransitivity

/-- The homomorphism induced by the identity transformation is the identity. -/
theorem groupSchemeMap_id {R : CommRingCat.{u}} {F : CommAlgCat.{u} R ⥤ GrpCat.{u}}
    {B : CommAlgCat.{u} R} (c : (F ⋙ forget GrpCat).CorepresentableBy B) :
    Corepresented.groupSchemeMap c c (𝟙 F) = 𝟙 _ := by
  apply Corepresented.hom_ext_affinePoints
  intro S f
  rw [Corepresented.groupSchemeMap_affinePoints]
  rfl

variable (k L P : Type u) [CommRing k] [CommRing L] [CommRing P]
  [Algebra k L] [Algebra L P] [Algebra k P] [IsScalarTower k L P]

/-- Tensor cancellation `P ⊗[L] (L ⊗[k] R) ≃ P ⊗[k] R`. -/
def tensorEquiv (R : Type u) [CommRing R] [Algebra k R] :
    P ⊗[L] (L ⊗[k] R) ≃ₐ[L] P ⊗[k] R :=
  Algebra.TensorProduct.cancelBaseChange k L L P R

@[simp] theorem tensorEquiv_tmul (R : Type u) [CommRing R] [Algebra k R]
    (p : P) (l : L) (r : R) :
    tensorEquiv k L P R (p ⊗ₜ (l ⊗ₜ r)) = (l • p) ⊗ₜ r := by
  simp [tensorEquiv]

/-- Tensor cancellation commutes with every map of test algebras. -/
theorem tensorEquiv_naturality {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] (g : R →ₐ[k] R') (x : P ⊗[L] (L ⊗[k] R)) :
    tensorEquiv k L P R' (Algebra.TensorProduct.lTensor (S := P) P
        (Algebra.TensorProduct.lTensor (S := L) L g) x) =
      Algebra.TensorProduct.lTensor (S := P) P g (tensorEquiv k L P R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul p y =>
    induction y using TensorProduct.inductionOn with
    | tmul l r => simp
    | add y z hy hz =>
      rw [TensorProduct.tmul_add, map_add, map_add, hy, hz, map_add, map_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

variable [Module.Finite L P] [Module.Projective L P]

instance weilGm_isAffine (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B] :
    IsAffine (WeilGm.groupScheme (CommRingCat.of A) B).X.left := by
  change IsAffine (Spec _)
  infer_instance

instance weilGm_locallyOfFiniteType (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B] :
    LocallyOfFiniteType (WeilGm.groupScheme (CommRingCat.of A) B).X.hom := by
  have := WeilGm.smooth (CommRingCat.of A) B
  infer_instance

local notation "G_L" => WeilGm.groupScheme (CommRingCat.of L) P

/-- The tensor-valued points of the inner restriction, after tensor cancellation. -/
def pointEquiv (R : CommAlgCat.{u} (CommRingCat.of k)) :
    (pointFunctor k L G_L).obj R ≃* (WeilGm.functor (CommRingCat.of k) P).obj R :=
  (Corepresented.affinePointsEquiv (WeilGm.functor (CommRingCat.of L) P)
      (WeilGm.corepresentableBy (CommRingCat.of L) P) ((tensorFunctor k L).obj R)).trans
    (Units.mapEquiv (tensorEquiv k L P R).toMulEquiv)

/-- The point equivalences are natural in the test algebra. -/
theorem pointEquiv_naturality {R R' : CommAlgCat.{u} (CommRingCat.of k)} (g : R ⟶ R')
    (x : (pointFunctor k L G_L).obj R) :
    pointEquiv k L P R' ((pointFunctor k L G_L).map g x) =
      (WeilGm.functor (CommRingCat.of k) P).map g (pointEquiv k L P R x) := by
  apply Units.ext
  have h := Corepresented.affinePointsEquiv_naturality (WeilGm.functor (CommRingCat.of L) P)
    (WeilGm.corepresentableBy (CommRingCat.of L) P) ((tensorFunctor k L).map g) x
  change (tensorEquiv k L P R' (Corepresented.affinePointsEquiv
      (WeilGm.functor (CommRingCat.of L) P) (WeilGm.corepresentableBy (CommRingCat.of L) P)
      ((tensorFunctor k L).obj R')
      ((algSpec (CommRingCat.of L)).map ((tensorFunctor k L).map g).op ≫ x)).val) = _
  erw [h]
  exact tensorEquiv_naturality k L P g.hom _

/-- The restricted point functor of `Res_{P/L} 𝔾ₘ` is the point functor of `Res_{P/k} 𝔾ₘ`. -/
def pointIso : pointFunctor k L G_L ≅ WeilGm.functor (CommRingCat.of k) P :=
  NatIso.ofComponents (fun R => (pointEquiv k L P R).toGrpIso) (by
    intro R R' g
    ext x
    exact pointEquiv_naturality k L P g x)

variable [Module.Finite k L] [Module.Projective k L] [Module.Finite k P] [Module.Projective k P]

/-- Transitivity of Weil restriction for the multiplicative group:
`Res_{L/k} (Res_{P/L} 𝔾ₘ) ≅ Res_{P/k} 𝔾ₘ`. -/
def iso : AffineWeil.groupScheme k L G_L ≅ WeilGm.groupScheme (CommRingCat.of k) P where
  hom := Corepresented.groupSchemeMap (AffineWeil.corepresentableBy k L G_L)
    (WeilGm.corepresentableBy (CommRingCat.of k) P) (pointIso k L P).hom
  inv := Corepresented.groupSchemeMap (WeilGm.corepresentableBy (CommRingCat.of k) P)
    (AffineWeil.corepresentableBy k L G_L) (pointIso k L P).inv
  hom_inv_id := by
    rw [Corepresented.groupSchemeMap_comp, Iso.hom_inv_id, groupSchemeMap_id]
  inv_hom_id := by
    rw [Corepresented.groupSchemeMap_comp, Iso.inv_hom_id, groupSchemeMap_id]

end Langlands.GroupScheme.AffineWeil.WeilGmTransitivity

namespace Langlands.GroupScheme.WeilGm

set_option backward.isDefEq.respectTransparency false

/-- The Weil restriction of `𝔾ₘ` from a finite product of intermediate fields of a finite
Galois extension is an induced torus: the indexed embedding characters form a permuted basis. -/
theorem isInducedTorus_pi_intermediateField (k M : Type u) [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] [IsGalois k M] {I : Type u} [Fintype I] [DecidableEq I]
    (E : I → IntermediateField k M) :
    IsInducedTorus (commGroupScheme (CommRingCat.of k) (∀ i, E i)) := by
  classical
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(Σ i, E i →ₐ[k] M), inferInstance,
      ⟨decompositionIso (CommRingCat.of k) (CommRingCat.of M) (∀ i, E i)
        (Σ i, E i →ₐ[k] M) (productEmbeddingDecomposition k M E)⟩⟩,
    (Σ i, E i →ₐ[k] M),
    (Pi.basisFun ℤ _).map (productEmbeddingCharacterEquiv k M E).symm.toIntLinearEquiv, ?_⟩
  intro σ j
  refine ⟨productEmbeddingPermutation k M E σ j, ?_⟩
  simp only [Module.Basis.map_apply, AddEquiv.coe_toIntLinearEquiv]
  rw [galoisRepresentation_productEmbeddingCharacterEquiv_symm]
  congr 1
  funext j'
  change (Pi.basisFun ℤ (Σ i, E i →ₐ[k] M) j) ((productEmbeddingPermutation k M E σ).symm j') =
    (Pi.basisFun ℤ (Σ i, E i →ₐ[k] M) (productEmbeddingPermutation k M E σ j)) j'
  simp only [Pi.basisFun_apply, Pi.single_apply]
  congr 1
  exact propext (productEmbeddingPermutation k M E σ).symm_apply_eq

/-- The Weil restriction of `𝔾ₘ` from a finite product of finite separable field
extensions is an induced torus. All factors embed into one finite Galois extension inside a
separable closure, where they become intermediate fields. -/
theorem isInducedTorus_pi_of_finite_separable (k : Type u) [Field k] {I : Type u} [Fintype I]
    [DecidableEq I] (F : I → Type u) [∀ i, Field (F i)] [∀ i, Algebra k (F i)]
    [∀ i, FiniteDimensional k (F i)] [∀ i, Algebra.IsSeparable k (F i)] :
    IsInducedTorus (commGroupScheme (CommRingCat.of k) (∀ i, F i)) := by
  let Ω := SeparableClosure k
  let f : ∀ i, F i →ₐ[k] Ω := fun i => IsSepClosed.lift
  let R : I → IntermediateField k Ω := fun i => (f i).fieldRange
  let e₁ : ∀ i, F i ≃ₐ[k] R i := fun i => AlgEquiv.ofInjectiveField (f i)
  have : ∀ i, FiniteDimensional k (R i) := fun i =>
    LinearEquiv.finiteDimensional (e₁ i).toLinearEquiv
  let K₀ : IntermediateField k Ω := ⨆ i, R i
  let M : IntermediateField k Ω := IntermediateField.normalClosure k K₀ Ω
  have : IsGalois k M := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  have h : ∀ i, R i ≤ M := fun i =>
    (le_iSup R i).trans (IntermediateField.le_normalClosure K₀)
  let E : I → IntermediateField k M := fun i => IntermediateField.restrict (h i)
  let e : (∀ i, F i) ≃ₐ[k] (∀ i, E i) :=
    AlgEquiv.piCongrRight fun i => (e₁ i).trans (IntermediateField.restrictAlgEquiv (h i))
  have : Module.Free k (∀ i, E i) := Module.Free.of_divisionRing k _
  have : Module.Projective k (∀ i, E i) := Module.Projective.of_free
  exact IsInducedTorus.of_iso (congrIso e) (isInducedTorus_pi_intermediateField k M E)

end Langlands.GroupScheme.WeilGm

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

/-- The isomorphism of group schemes underlying an isomorphism of commutative group schemes. -/
def CommGroupScheme.toGrpIso {S : Scheme.{u}} {G H : CommGroupScheme S} (e : G ≅ H) :
    G.toGrp ≅ H.toGrp where
  hom := CommGroupScheme.groupHom e.hom
  inv := CommGroupScheme.groupHom e.inv
  hom_inv_id := congrArg Additive.toMul e.hom_inv_id
  inv_hom_id := congrArg Additive.toMul e.inv_hom_id

/-- An induced torus over a field is the Weil restriction of `𝔾ₘ` from a finite product of
finite separable field extensions, as group schemes. -/
theorem IsInducedTorus.exists_weilGm_iso {L : Type u} [Field L]
    {U : CommGroupScheme (Spec (CommRingCat.of L))} (h : IsInducedTorus U) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra L M) (_ : FiniteDimensional L M)
      (_ : IsGalois L M) (n : ℕ) (E : Fin n → IntermediateField L M),
      Nonempty (U ≅ WeilGm.commGroupScheme (CommRingCat.of L) (∀ i, E i)) := by
  obtain ⟨M, _, _, hM, hG, hs, -⟩ := id h
  obtain ⟨n, E, he⟩ := inducedTorusWeilDecomposition L M U hs h
  exact ⟨M, _, _, hM, hG, n, E, he⟩

/-- An induced torus over a field has affine total space. -/
theorem IsInducedTorus.isAffine {L : Type u} [Field L]
    {U : CommGroupScheme (Spec (CommRingCat.of L))} (h : IsInducedTorus U) :
    IsAffine U.X.left := by
  obtain ⟨M, _, _, _, _, n, E, ⟨e⟩⟩ := h.exists_weilGm_iso
  have : Module.Free L (∀ i, E i) := Module.Free.of_divisionRing L _
  have : Module.Projective L (∀ i, E i) := Module.Projective.of_free
  have hV : IsAffine (WeilGm.groupScheme (CommRingCat.of L) (∀ i, E i)).X.left :=
    AffineWeil.WeilGmTransitivity.weilGm_isAffine L (∀ i, E i)
  let g := (Grp.forget _ ⋙ Over.forget _).mapIso (CommGroupScheme.toGrpIso e)
  exact @IsAffine.of_isIso _ _ g.hom _ hV

/-- An induced torus over a field is locally of finite type. -/
theorem IsInducedTorus.locallyOfFiniteType {L : Type u} [Field L]
    {U : CommGroupScheme (Spec (CommRingCat.of L))} (h : IsInducedTorus U) :
    LocallyOfFiniteType U.X.hom := by
  obtain ⟨M, _, _, _, _, n, E, ⟨e⟩⟩ := h.exists_weilGm_iso
  let g := (Grp.forget _ ⋙ Over.forget _).mapIso (CommGroupScheme.toGrpIso e)
  have : IsIso (CommGroupScheme.groupHom e.hom).hom.hom.left := g.isIso_hom
  have := WeilGm.smooth (CommRingCat.of L) (∀ i, E i)
  rw [← Over.w (CommGroupScheme.groupHom e.hom).hom.hom]
  infer_instance

end Langlands.GroupScheme

namespace Langlands.GroupScheme.AffineWeil

set_option backward.isDefEq.respectTransparency false

/-- Weil restriction along a finite separable field extension `L/k` carries induced `L`-tori
to induced `k`-tori. -/
theorem isInducedTorus_commGroupScheme (k L : Type u) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [Algebra.IsSeparable k L]
    (U : CommGroupScheme (Spec (CommRingCat.of L))) [IsAffine U.X.left]
    [LocallyOfFiniteType U.X.hom] (h : IsInducedTorus U) :
    IsInducedTorus (commGroupScheme k L U.toGrp) := by
  classical
  obtain ⟨M, _, _, _, _, n, E, ⟨e⟩⟩ := h.exists_weilGm_iso
  let : Algebra k M := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let P := ∀ i, E i
  have : Module.Finite k P := Module.Finite.trans L P
  have : Module.Free k P := Module.Free.of_divisionRing k P
  have : Module.Projective k P := Module.Projective.of_free
  have : Module.Free L P := Module.Free.of_divisionRing L P
  have : Module.Projective L P := Module.Projective.of_free
  let f := CommGroupScheme.toGrpIso e
  let f' : groupScheme k L U.toGrp ≅ groupScheme k L (WeilGm.groupScheme (CommRingCat.of L) P) :=
    { hom := map k L f.hom
      inv := map k L f.inv
      hom_inv_id := by rw [← map_comp, f.hom_inv_id, map_id]
      inv_hom_id := by rw [← map_comp, f.inv_hom_id, map_id] }
  let q : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
  have : ∀ i, FiniteDimensional k (E i) := fun i => Module.Finite.trans L (E i)
  have : ∀ i, Algebra.IsSeparable k (E i) := fun i => Algebra.IsSeparable.trans k L (E i)
  exact IsInducedTorus.of_iso
    (f' ≪≫ WeilGmTransitivity.iso k L P ≪≫
      (WeilGm.congrIso (AlgEquiv.piCongrLeft k (fun i => E i) q)).symm)
    (WeilGm.isInducedTorus_pi_of_finite_separable k (fun j => E (q j)))

/-- Weil restriction along a finite separable field extension `L/k` of the base change `T_L`
of a `k`-group scheme `T` is an induced `k`-torus whenever `T_L` is an induced `L`-torus. -/
theorem isInducedTorus_commGroupScheme_of_isInduced (k L : Type u) [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] [Algebra.IsSeparable k L]
    (T : CommGroupScheme (Spec (CommRingCat.of k)))
    [IsAffine (GaloisPointComparison.baseChanged k L T.toGrp).X.left]
    [LocallyOfFiniteType (GaloisPointComparison.baseChanged k L T.toGrp).X.hom]
    (h : IsInducedTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)) :
    IsInducedTorus
      (commGroupScheme k L (GaloisPointComparison.baseChanged k L T.toGrp)) :=
  @isInducedTorus_commGroupScheme k L _ _ _ _ _
    ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T) ‹_› ‹_› h

end Langlands.GroupScheme.AffineWeil
