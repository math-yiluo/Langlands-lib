import Langlands.GroupScheme.Torus.WeilRestrictionProductCharacters
import Langlands.GroupScheme.Torus.MultiplicativeTypeGaloisFullFaithfulnessProof
import Langlands.GroupScheme.Torus.LatticeGaloisScalarExtension
import Langlands.GroupScheme.SimplyConnected.TrivialStarInnerTwist
import Langlands.GroupScheme.Torus.GaloisCharacterFunctor
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity
import Langlands.GroupScheme.Torus.InducedWeilDecompositionProof
import Mathlib.FieldTheory.Galois.Basic

/-! # Factorization of maps from Weil-restricted multiplicative groups through smaller fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option quotPrecheck false

namespace Langlands.GroupScheme

namespace WeilProductRestriction

section GaloisTheory

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]

/-- Two `k`-embeddings of an intermediate field `A` into a finite Galois extension `L` that agree
on `A ⊓ B`, for an intermediate field `B` Galois over `k`, differ by an automorphism of `L`
fixing `B`. -/
theorem exists_mem_fixingSubgroup_comp_eq (A B : IntermediateField k L) [IsGalois k B]
    (τ τ' : A →ₐ[k] L) (h : ∀ x : A, (x : L) ∈ B → τ x = τ' x) :
    ∃ g : L ≃ₐ[k] L, g ∈ B.fixingSubgroup ∧ ∀ x : A, τ' x = g (τ x) := by
  let σ : L ≃ₐ[k] L :=
    AlgEquiv.ofBijective (τ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
  let σ' : L ≃ₐ[k] L :=
    AlgEquiv.ofBijective (τ'.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
  have hσ (x : A) : σ x = τ x := by
    have e : (τ.liftNormal L) (x : L) = τ x := by simpa using τ.liftNormal_commutes L x
    exact e
  have hσ' (x : A) : σ' x = τ' x := by
    have e : (τ'.liftNormal L) (x : L) = τ' x := by simpa using τ'.liftNormal_commutes L x
    exact e
  have hρ : σ⁻¹ * σ' ∈ (A ⊓ B).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hyA : y ∈ A := (IntermediateField.mem_inf.mp hy).1
    have hyB : y ∈ B := (IntermediateField.mem_inf.mp hy).2
    change σ.symm (σ' y) = y
    have e := hσ' ⟨y, hyA⟩
    rw [← h ⟨y, hyA⟩ hyB, ← hσ ⟨y, hyA⟩] at e
    change σ' y = σ y at e
    rw [e, AlgEquiv.symm_apply_apply]
  have hsup : (A ⊓ B).fixingSubgroup = B.fixingSubgroup ⊔ A.fixingSubgroup := by
    have e := (IsGalois.intermediateFieldEquivSubgroup (F := k) (E := L)).map_inf A B
    have e' := congrArg OrderDual.ofDual e
    simp only [IsGalois.intermediateFieldEquivSubgroup_apply] at e'
    exact e'.trans (sup_comm A.fixingSubgroup B.fixingSubgroup)
  rw [hsup] at hρ
  have hρ' : σ⁻¹ * σ' ∈ ((B.fixingSubgroup ⊔ A.fixingSubgroup : Subgroup (L ≃ₐ[k] L)) :
      Set (L ≃ₐ[k] L)) := hρ
  rw [Subgroup.normal_mul] at hρ'
  obtain ⟨n, hn, a, ha, hdec⟩ := hρ'
  change n * a = σ⁻¹ * σ' at hdec
  refine ⟨σ * n * σ⁻¹, ?_, ?_⟩
  · exact (inferInstance : B.fixingSubgroup.Normal).conj_mem n hn σ
  · intro x
    have hσ'eq : σ' = σ * (n * a) := by
      rw [hdec, mul_inv_cancel_left]
    have hax : a x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).mp ha x x.2
    rw [← hσ' x, ← hσ x, hσ'eq]
    change σ (n (a x)) = σ (n (σ.symm (σ x)))
    rw [hax, AlgEquiv.symm_apply_apply]

end GaloisTheory

section SplitAction

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- If `T` splits over an intermediate field `B` of `L/k`, every automorphism of `L` fixing `B`
acts trivially on the characters of `T_L`. -/
theorem galoisRepresentation_eq_self_of_mem_fixingSubgroup
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (B : IntermediateField k L)
    (hB : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k B)).obj T).toGrp)
    {g : L ≃ₐ[k] L} (hg : g ∈ B.fixingSubgroup)
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)) :
    characterLattice.galoisRepresentation k L T g χ = χ := by
  have hc : algebraBaseMap B L ≫ algebraBaseMap k B = algebraBaseMap k L := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq k B L]
  let σ : L ≃ₐ[B] L := B.fixingSubgroupEquiv ⟨g, hg⟩
  have hσ : σ.restrictScalars k = g := AlgEquiv.ext fun _ => rfl
  have h := characterLattice.galoisRepresentation_scalarExtension hc T σ χ
  rw [hσ, TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus _ hB] at h
  exact (cancel_epi _).mp h

end SplitAction

section Splitting

/-- Splitting over a field is transported along an isomorphism of extensions. -/
theorem isSplitTorus_of_algEquiv {k E E' : Type u} [Field k] [Field E] [Field E'] [Algebra k E]
    [Algebra k E'] (e : E ≃ₐ[k] E') {T : GroupScheme (Spec (CommRingCat.of k))}
    (h : IsSplitTorus (GaloisPointComparison.baseChanged k E T)) :
    IsSplitTorus (GaloisPointComparison.baseChanged k E' T) := by
  let : Algebra E E' := e.toRingHom.toAlgebra
  have : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq' e.toAlgHom.comp_algebraMap.symm
  exact IsSplitTorus.baseChange_fieldTower k E E' T h

/-- Splitting over an intermediate field persists over every larger intermediate field. -/
theorem isSplitTorus_of_le {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {E E' : IntermediateField k Ω} (hle : E ≤ E') {T : GroupScheme (Spec (CommRingCat.of k))}
    (h : IsSplitTorus (GaloisPointComparison.baseChanged k E T)) :
    IsSplitTorus (GaloisPointComparison.baseChanged k E' T) := by
  let : Algebra E E' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k E E' :=
    IsScalarTower.of_algebraMap_eq' (IntermediateField.inclusion hle).comp_algebraMap.symm
  exact IsSplitTorus.baseChange_fieldTower k E E' T h

end Splitting

section Diagonal

variable {L : Type u} [Field L]

/-- A commutative group scheme whose underlying group is a split torus is isomorphic to a
diagonalizable group scheme with a finitely generated character group. -/
theorem exists_iso_diagonalizable {X : CommGroupScheme (Spec (CommRingCat.of L))}
    (hX : IsSplitTorus X.toGrp) :
    ∃ (I : Type u) (_ : Finite I),
      Nonempty (X ≅ Diagonalizable.groupScheme (CommRingCat.of L) (I → ℤ)) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hX
  classical
  let := Fintype.ofFinite I
  exact ⟨I, hI, ⟨CommGroupScheme.isoOfGroupIso
    (e ≪≫ (Diagonalizable.splitIso (CommRingCat.of L) (AddEquiv.refl (I → ℤ))).symm)⟩⟩

end Diagonal

section Factorization

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
  {I : Type u} [Fintype I] [DecidableEq I] (E : I → IntermediateField k L)
  (B : IntermediateField k L)

/-- The intersections `E i ⊓ B`. -/
abbrev restrictedFields (i : I) : IntermediateField k L := E i ⊓ B

/-- Restriction of an embedding of `E i` to `E i ⊓ B`. -/
def restrictIndex (j : Σ i, E i →ₐ[k] L) : Σ i, restrictedFields E B i →ₐ[k] L :=
  ⟨j.1, j.2.comp (IntermediateField.inclusion inf_le_left)⟩

/-- An extension of an embedding of `E i ⊓ B` to `E i`, through an automorphism of `L`. -/
def extendIndex (j : Σ i, restrictedFields E B i →ₐ[k] L) : Σ i, E i →ₐ[k] L :=
  ⟨j.1, (j.2.liftNormal L).comp (E j.1).val⟩

omit [FiniteDimensional k L] [Fintype I] [DecidableEq I] in
theorem extendIndex_apply_of_mem (j : Σ i, restrictedFields E B i →ₐ[k] L) (x : E j.1)
    (hx : (x : L) ∈ B) :
    (extendIndex E B j).2 x = j.2 ⟨x, IntermediateField.mem_inf.mpr ⟨x.2, hx⟩⟩ := by
  have e := j.2.liftNormal_commutes L ⟨x, IntermediateField.mem_inf.mpr ⟨x.2, hx⟩⟩
  change (j.2.liftNormal L) (x : L) = _
  simpa using e

omit [FiniteDimensional k L] [Fintype I] [DecidableEq I] in
theorem restrictIndex_extendIndex (j : Σ i, restrictedFields E B i →ₐ[k] L) :
    restrictIndex E B (extendIndex E B j) = j := by
  obtain ⟨i, ρ⟩ := j
  refine Sigma.ext rfl (heq_of_eq (AlgHom.ext fun y => ?_))
  have hy := IntermediateField.mem_inf.mp y.2
  exact extendIndex_apply_of_mem E B ⟨i, ρ⟩ ⟨y, hy.1⟩ hy.2

local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap k L)
local notation "W" => WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, E i)
local notation "W''" => WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, restrictedFields E B i)
local notation "eW" => WeilGm.productEmbeddingCharacterEquiv k L E
local notation "eW''" => WeilGm.productEmbeddingCharacterEquiv k L (restrictedFields E B)

/-- The coefficient of the pullback of a character of `T_L` at an embedding of `E i` depends
only on its restriction to `E i ⊓ B`, when `T` splits over the Galois intermediate field `B`. -/
theorem coefficient_eq_of_agree [IsGalois k B] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hB : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k B)).obj T).toGrp)
    (f : W ⟶ T) (χ : characterLattice ((BC).obj T)) (i : I) (τ τ' : E i →ₐ[k] L)
    (h : ∀ x : E i, (x : L) ∈ B → τ x = τ' x) :
    eW ((BC).map f ≫ χ) ⟨i, τ⟩ = eW ((BC).map f ≫ χ) ⟨i, τ'⟩ := by
  obtain ⟨g, hg, hgτ⟩ := exists_mem_fixingSubgroup_comp_eq (E i) B τ τ' h
  have hτ' : τ' = (g.symm.symm : L ≃ₐ[k] L).toAlgHom.comp τ :=
    AlgHom.ext fun x => hgτ x
  have hg' : g⁻¹ ∈ B.fixingSubgroup := B.fixingSubgroup.inv_mem hg
  have e1 := WeilGm.productEmbeddingCharacterEquiv_galoisRepresentation k L E g⁻¹
    ((BC).map f ≫ χ)
  rw [characterLattice.galoisRepresentation_naturality,
    galoisRepresentation_eq_self_of_mem_fixingSubgroup T B hB hg'] at e1
  have e2 := congrFun e1 ⟨i, τ⟩
  rw [e2, hτ']
  rfl

/-- The pullback along the restriction of indices, as a map of character lattices. -/
def restrictionPullback : characterLattice ((BC).obj W'') →+ characterLattice ((BC).obj W) :=
  AddMonoidHom.mk' (fun χ => (eW).symm (fun j => eW'' χ (restrictIndex E B j))) fun a b => by
    rw [← map_add]
    congr 1
    funext j
    simp only [map_add, Pi.add_apply]

theorem restrictionPullback_apply (χ : characterLattice ((BC).obj W'')) :
    restrictionPullback E B χ = (eW).symm (fun j => eW'' χ (restrictIndex E B j)) :=
  rfl

theorem restrictionPullback_equivariant (σ : L ≃ₐ[k] L) (χ : characterLattice ((BC).obj W'')) :
    restrictionPullback E B
        (characterLattice.galoisRepresentation k L
          (WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, restrictedFields E B i)) σ χ) =
      characterLattice.galoisRepresentation k L W σ (restrictionPullback E B χ) := by
  rw [restrictionPullback_apply, restrictionPullback_apply,
    WeilGm.galoisRepresentation_productEmbeddingCharacterEquiv_symm,
    WeilGm.productEmbeddingCharacterEquiv_galoisRepresentation]
  rfl

variable {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- The pullback along the extension of indices of the coefficients of `f^* χ`. -/
def extensionPullback (f : W ⟶ T) : characterLattice ((BC).obj T) →+ characterLattice ((BC).obj W'') :=
  AddMonoidHom.mk' (fun χ => (eW'').symm (fun j => eW ((BC).map f ≫ χ) (extendIndex E B j)))
    fun a b => by
      rw [← map_add]
      congr 1
      funext j
      simp only [Preadditive.comp_add, map_add, Pi.add_apply]

theorem extensionPullback_apply (f : W ⟶ T) (χ : characterLattice ((BC).obj T)) :
    extensionPullback E B f χ =
      (eW'').symm (fun j => eW ((BC).map f ≫ χ) (extendIndex E B j)) :=
  rfl

theorem extensionPullback_equivariant [IsGalois k B]
    (hB : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k B)).obj T).toGrp)
    (f : W ⟶ T) (σ : L ≃ₐ[k] L) (χ : characterLattice ((BC).obj T)) :
    extensionPullback E B f (characterLattice.galoisRepresentation k L T σ χ) =
      characterLattice.galoisRepresentation k L
        (WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, restrictedFields E B i)) σ
        (extensionPullback E B f χ) := by
  rw [extensionPullback_apply, extensionPullback_apply,
    WeilGm.galoisRepresentation_productEmbeddingCharacterEquiv_symm,
    ← characterLattice.galoisRepresentation_naturality,
    WeilGm.productEmbeddingCharacterEquiv_galoisRepresentation]
  refine congrArg (eW'').symm (funext fun j => ?_)
  apply coefficient_eq_of_agree E B hB f χ
  intro x hx
  change σ.symm ((extendIndex E B j).2 x) =
    (extendIndex E B ⟨j.1, σ.symm.toAlgHom.comp j.2⟩).2 x
  rw [extendIndex_apply_of_mem E B j x hx,
    extendIndex_apply_of_mem E B ⟨j.1, σ.symm.toAlgHom.comp j.2⟩ x hx]
  rfl

theorem restrictionPullback_extensionPullback [IsGalois k B]
    (hB : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k B)).obj T).toGrp)
    (f : W ⟶ T) (χ : characterLattice ((BC).obj T)) :
    restrictionPullback E B (extensionPullback E B f χ) = (BC).map f ≫ χ := by
  rw [restrictionPullback_apply, extensionPullback_apply]
  conv_rhs => rw [← (eW).symm_apply_apply ((BC).map f ≫ χ)]
  refine congrArg (eW).symm (funext fun j => ?_)
  rw [AddEquiv.apply_symm_apply]
  obtain ⟨i, τ⟩ := j
  apply coefficient_eq_of_agree E B hB f χ
  intro x hx
  exact extendIndex_apply_of_mem E B (restrictIndex E B ⟨i, τ⟩) x hx

/-- **Factorization through the intersections with a splitting field.** Let `L/k` be finite
Galois, `E i` finitely many intermediate fields and `B` an intermediate field Galois over `k` over
which `T` splits. Every homomorphism `Res_{(∏ E i)/k} 𝔾ₘ → T` factors through a homomorphism
`Res_{(∏ E i)/k} 𝔾ₘ → Res_{(∏ (E i ⊓ B))/k} 𝔾ₘ`. -/
theorem exists_factorization [IsGalois k B]
    (hB : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k B)).obj T).toGrp)
    (f : W ⟶ T) : ∃ (N : W ⟶ W'') (g : W'' ⟶ T), N ≫ g = f := by
  classical
  have hL : IsSplitTorus ((BC).obj T).toGrp :=
    IsSplitTorus.baseChange_fieldTower k B L T.toGrp hB
  have hW : IsSplitTorus ((BC).obj W).toGrp :=
    IsSplitTorus.of_iso (CommGroupScheme.toGrpIso (WeilGm.productEmbeddingCommIso k L E))
      (isSplitTorus_splitTorus _)
  have hW'' : IsSplitTorus ((BC).obj W'').toGrp :=
    IsSplitTorus.of_iso
      (CommGroupScheme.toGrpIso (WeilGm.productEmbeddingCommIso k L (restrictedFields E B)))
      (isSplitTorus_splitTorus _)
  obtain ⟨JT, _, ⟨iT⟩⟩ := exists_iso_diagonalizable hL
  obtain ⟨JW, _, ⟨iW⟩⟩ := exists_iso_diagonalizable hW
  obtain ⟨JW'', _, ⟨iW''⟩⟩ := exists_iso_diagonalizable hW''
  have : AddGroup.FG (JT → ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  have : AddGroup.FG (JW → ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  have : AddGroup.FG (JW'' → ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  obtain ⟨N, hN, -⟩ := (multiplicativeTypeGaloisFullFaithfulness k L W W'' _ _ iW iW''
    (restrictionPullback E B)).mp (fun σ χ => restrictionPullback_equivariant E B σ χ)
  obtain ⟨g, hg, -⟩ := (multiplicativeTypeGaloisFullFaithfulness k L W'' T _ _ iW'' iT
    (extensionPullback E B f)).mp (fun σ χ => extensionPullback_equivariant E B hB f σ χ)
  let Ff : characterLattice ((BC).obj T) →+ characterLattice ((BC).obj W) :=
    AddMonoidHom.mk' (fun χ => (BC).map f ≫ χ) fun a b => Preadditive.comp_add _ _ _ _ _ _
  have hf := (multiplicativeTypeGaloisFullFaithfulness k L W T _ _ iW iT Ff).mp
    (fun σ χ => (characterLattice.galoisRepresentation_naturality k L f σ χ).symm)
  refine ⟨N, g, hf.unique (fun χ => ?_) (fun χ => rfl)⟩
  rw [Functor.map_comp, Category.assoc, hg, hN, extensionPullback_apply,
    ← extensionPullback_apply, restrictionPullback_extensionPullback E B hB f χ]
  rfl

end Factorization

section Induced

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]

/-- An induced torus split by the finite Galois extension `L` is the Weil restriction of `𝔾ₘ`
from a finite product of intermediate fields of `L`, indexed by a type in the universe of `k`. -/
theorem exists_weilGm_iso {S : CommGroupScheme (Spec (CommRingCat.of k))} (hS : IsInducedTorus S)
    (hSL : IsSplitTorus (GaloisPointComparison.baseChanged k L S.toGrp)) :
    ∃ (I : Type u) (_ : Fintype I) (_ : DecidableEq I) (E : I → IntermediateField k L),
      Nonempty (S ≅ WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, E i)) := by
  classical
  obtain ⟨n, E, ⟨e⟩⟩ := inducedTorusWeilDecomposition k L S hSL hS
  let E' : ULift.{u} (Fin n) → IntermediateField k L := fun i => E i.down
  let reindex : (∀ i, E i) ≃ₐ[k] (∀ i, E' i) :=
    (AlgEquiv.piCongrLeft k (fun i : Fin n => E i) Equiv.ulift).symm
  exact ⟨ULift.{u} (Fin n), inferInstance, inferInstance, E',
    ⟨e ≪≫ WeilGm.commCongrIso reindex⟩⟩

/-- **Factorization of maps from induced tori.** Let `L/k` be finite Galois and `B` an
intermediate field Galois over `k` over which `T` splits. Every homomorphism `S → T` from an
induced torus `S` split by `L` factors through the Weil restriction of `𝔾ₘ` from a finite
product of intermediate fields of `L` contained in `B`. -/
theorem exists_factorization_of_isInducedTorus {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (B : IntermediateField k L) [IsGalois k B]
    (hB : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k B)).obj T).toGrp)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (hS : IsInducedTorus S)
    (hSL : IsSplitTorus (GaloisPointComparison.baseChanged k L S.toGrp)) (f : S ⟶ T) :
    ∃ (I : Type u) (_ : Fintype I) (_ : DecidableEq I) (D : I → IntermediateField k L),
      (∀ i, D i ≤ B) ∧ ∃ (a : S ⟶ WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, D i))
        (g : WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, D i) ⟶ T), a ≫ g = f := by
  obtain ⟨I, _, _, E, ⟨e⟩⟩ := exists_weilGm_iso hS hSL
  obtain ⟨N, g, hNg⟩ := exists_factorization E B hB (e.inv ≫ f)
  refine ⟨I, inferInstance, inferInstance, restrictedFields E B, fun i => inf_le_right,
    e.hom ≫ N, g, ?_⟩
  rw [Category.assoc, hNg, Iso.hom_inv_id_assoc]

end Induced

section MapIso

/-- Mapping finitely many intermediate fields along an embedding of the ambient field gives an
isomorphic Weil restriction of `𝔾ₘ`. -/
def mapWeilGmIso {k L Ω : Type u} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω]
    (emb : L →ₐ[k] Ω) {I : Type u} [Fintype I] (D : I → IntermediateField k L)
    [∀ i, FiniteDimensional k (D i)] [∀ i, FiniteDimensional k ((D i).map emb)] :
    WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, D i) ≅
      WeilGm.commGroupScheme (CommRingCat.of k) (∀ i, (D i).map emb) :=
  WeilGm.commCongrIso (AlgEquiv.piCongrRight fun i => (D i).equivMap emb)

end MapIso

end WeilProductRestriction

end Langlands.GroupScheme
