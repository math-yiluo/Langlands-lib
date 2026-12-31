import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Reductive.RankOneCentralCoverRoots
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.ImageGenerationSubgroup
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Adjoining a central split torus -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.CommGroupScheme
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Group.MatrixTorusExtension

local notation "CBase" => Spec (CommRingCat.of ℂ)
variable {G : GroupScheme CBase} {T C : CommGroupScheme CBase} (i : T.toGrp ⟶ G)

/-- Coordinates on product characters. -/
def coordinates (T C : CommGroupScheme CBase) :
    characterLattice (prod T C) ≃ₗ[ℤ] characterLattice T × characterLattice C :=
  AddEquiv.toIntLinearEquiv {
    toFun := fun χ => (prodInl T C ≫ χ, prodInr T C ≫ χ)
    invFun := fun x => prodFst T C ≫ x.1 + prodSnd T C ≫ x.2
    left_inv := fun χ => by
      simp only [← Category.assoc,← Preadditive.add_comp,prod_decomposition,Category.id_comp]
    right_inv := fun x => by
      apply Prod.ext <;> simp [Preadditive.comp_add,← Category.assoc]
    map_add' := fun χ ψ => by apply Prod.ext <;> simp [Preadditive.comp_add] }

theorem coords_fst (χ : characterLattice T) :
    coordinates T C (prodFst T C ≫ χ) = (χ,0) := by
  change (prodInl T C ≫ prodFst T C ≫ χ, prodInr T C ≫ prodFst T C ≫ χ) = _
  simp [← Category.assoc]

abbrev inl (G : GroupScheme CBase) (C : CommGroupScheme CBase) : G ⟶ G ⊗ C.toGrp :=
  lift (𝟙 G) (1 : G ⟶ C.toGrp)

abbrev inr (G : GroupScheme CBase) (C : CommGroupScheme CBase) : C.toGrp ⟶ G ⊗ C.toGrp :=
  lift (0 : C.toGrp ⟶ G) (𝟙 C.toGrp)

abbrev incl (i : T.toGrp ⟶ G) (C : CommGroupScheme CBase) : (prod T C).toGrp ⟶ G ⊗ C.toGrp :=
  i ⊗ₘ 𝟙 C.toGrp

theorem inl_square : CommGroupScheme.groupHom (prodInl T C) ≫ incl i C = i ≫ inl G C := by
  change lift (𝟙 T.toGrp) (1 : T.toGrp ⟶ C.toGrp) ≫ (i ⊗ₘ 𝟙 C.toGrp) = _
  apply CartesianMonoidalCategory.hom_ext <;> simp [inl]

theorem inr_square : CommGroupScheme.groupHom (prodInr T C) ≫ incl i C = inr G C := by
  change lift (0 : C.toGrp ⟶ T.toGrp) (𝟙 C.toGrp) ≫ (i ⊗ₘ 𝟙 C.toGrp) = _
  apply CartesianMonoidalCategory.hom_ext <;> simp [inr]

theorem product_maximal (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hC : IsSplitTorus C.toGrp) : IsMaximalTorus (T := prod T C) (incl i C) := by
  have hj : IsClosedSubgroup (incl i C) := by
    have : IsClosedImmersion i.hom.hom.left := hi.2.1
    change IsClosedImmersion (i.hom.hom ⊗ₘ 𝟙 C.toGrp.X).left
    exact ImageGeneration.isClosedImmersion_tensorHom_left _ _
  apply isMaximalTorus_of_torusCentralizer_eq (hi.1.tensor hC.isTorus) hj
  refine le_antisymm ?_ (range_le_torusCentralizer _)
  intro U g hg
  have hf : g ≫ fst G.X C.X ∈ (torusCentralizer i).carrier U := by
    intro V a x
    have h := congrArg (fun z => (productPointsEquiv G C.toGrp V z).1)
      (hg V a (lift x (1 : V ⟶ C.X))).eq
    simp only [map_mul,Prod.fst_mul,productPointsEquiv_fst] at h
    have hx : (lift x (1 : V ⟶ C.X) ≫ (incl i C).hom.hom) ≫ fst G.X C.X = x ≫ i.hom.hom := by
      change (lift x (1 : V ⟶ C.X) ≫ (i.hom.hom ⊗ₘ 𝟙 C.X)) ≫ fst G.X C.X = _
      simp
    rw [hx,Category.assoc] at h
    exact h
  rw [maximalTorusCentralizer ℂ G hG T i hi,SubgroupFunctor.mem_range] at hf
  obtain ⟨t,ht⟩ := hf
  refine ⟨lift t (g ≫ snd G.X C.X),?_⟩
  change lift t (g ≫ snd G.X C.X) ≫ (i.hom.hom ⊗ₘ 𝟙 C.X) = g
  apply CartesianMonoidalCategory.hom_ext <;> simp [ht]

section Roots
variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom (G ⊗ C.toGrp).X.hom] [LocallyOfFiniteType (G ⊗ C.toGrp).X.hom]

theorem fst_root (hT : IsSplitTorus T.toGrp) (hC : IsSplitTorus C.toGrp)
    {α : characterLattice T} (hα : α ∈ GroupScheme.roots i) :
    prodFst T C ≫ α ∈ GroupScheme.roots (incl i C) := by
  have : Mono (inl G C).hom.hom := by
    have h : (inl G C).hom.hom ≫ (fst G C.toGrp).hom.hom = 𝟙 _ :=
      congrArg (fun f => f.hom.hom) (lift_fst (𝟙 G) (1 : G ⟶ C.toGrp))
    exact mono_of_mono_fac h
  have h := roots_subset_comp (inl G C) i hα
  rw [← inl_square] at h
  obtain ⟨χ,hχ,hx⟩ := ((mem_roots_comp_iff (hT.tensor hC) hT (prodInl T C) (incl i C) α).mp h).2
  obtain ⟨β,_,rfl⟩ := exists_root_of_mem_roots_tensor_comm C i hT hC hχ
  rw [← Category.assoc,prodInl_fst,Category.id_comp] at hx
  rwa [← hx]

end Roots

section Weyl

private theorem prodMap_inv {a b : T ⟶ T} (h : a ≫ b = 𝟙 T) :
    Additive.ofMul (CommGroupScheme.groupHom a ⊗ₘ 𝟙 C.toGrp) ≫
      (Additive.ofMul (CommGroupScheme.groupHom b ⊗ₘ 𝟙 C.toGrp) : prod T C ⟶ prod T C) =
      𝟙 (prod T C) := by
  have h' : CommGroupScheme.groupHom a ≫ CommGroupScheme.groupHom b = 𝟙 T.toGrp :=
    congrArg CommGroupScheme.groupHom h
  change Additive.ofMul ((CommGroupScheme.groupHom a ⊗ₘ 𝟙 C.toGrp) ≫
    (CommGroupScheme.groupHom b ⊗ₘ 𝟙 C.toGrp)) = Additive.ofMul (𝟙 (T.toGrp ⊗ C.toGrp))
  rw [tensorHom_comp_tensorHom,h',Category.id_comp,id_tensorHom_id]

/-- Lift a normalizer point using the unit of the central factor. -/
theorem product_action [Mono i.hom.hom.left] [Mono (incl i C).hom.hom.left]
    (u : normalizerPoints i) :
    ∃ v : normalizerPoints (incl i C), ∀ (χ : characterLattice T) (ψ : characterLattice C),
      weylAction (incl i C) v ((coordinates T C).symm (χ,ψ)) =
        (coordinates T C).symm (weylAction i u χ,ψ) := by
  obtain ⟨σ,hσ⟩ := u.property
  let τ : prod T C ≅ prod T C :=
    ⟨Additive.ofMul (CommGroupScheme.groupHom σ.hom ⊗ₘ 𝟙 C.toGrp),
      Additive.ofMul (CommGroupScheme.groupHom σ.inv ⊗ₘ 𝟙 C.toGrp),
      prodMap_inv σ.hom_inv_id,prodMap_inv σ.inv_hom_id⟩
  let n : Over.mk (𝟙 CBase) ⟶ (G ⊗ C.toGrp).X := lift u.val (1 : Over.mk (𝟙 CBase) ⟶ C.X)
  have hn : IsNormalizingPoint (incl i C) n τ := by
    have h1 : n ≫ (fst G C.toGrp).hom.hom = u.val := lift_fst _ _
    have h2 : n ≫ (snd G C.toGrp).hom.hom = 1 := lift_snd _ _
    change (i ⊗ₘ 𝟙 C.toGrp) ≫ ((G ⊗ C.toGrp).innerIso n).hom =
      (CommGroupScheme.groupHom σ.hom ⊗ₘ 𝟙 C.toGrp) ≫ (i ⊗ₘ 𝟙 C.toGrp)
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,innerIso_hom_comp,h1,← Category.assoc,tensorHom_fst,
        Category.assoc,show i ≫ (G.innerIso u.val).hom = _ from hσ,
        Category.assoc,tensorHom_fst,← Category.assoc (_ ⊗ₘ _),tensorHom_fst,Category.assoc]
    · simp only [Category.assoc,innerIso_hom_comp,h2,innerIso_one_hom,Category.comp_id,
        tensorHom_snd]
  let v : normalizerPoints (incl i C) := ⟨n,τ,hn⟩
  refine ⟨v,fun χ ψ => ?_⟩
  have hf : τ.inv ≫ prodFst T C = prodFst T C ≫ σ.inv :=
    congrArg Additive.ofMul (tensorHom_fst (CommGroupScheme.groupHom σ.inv) (𝟙 C.toGrp))
  have hs : τ.inv ≫ prodSnd T C = prodSnd T C :=
    congrArg Additive.ofMul ((tensorHom_snd (CommGroupScheme.groupHom σ.inv) (𝟙 C.toGrp)).trans
      (Category.comp_id _))
  rw [weylAction_eq (incl i C) (n := v) hn,weylAction_eq i (n := u) hσ]
  change τ.inv ≫ (prodFst T C ≫ χ + prodSnd T C ≫ ψ) = prodFst T C ≫ σ.inv ≫ χ + prodSnd T C ≫ ψ
  rw [Preadditive.comp_add,← Category.assoc,hf,← Category.assoc τ.inv,hs,Category.assoc]

end Weyl
end Langlands.Group.MatrixTorusExtension
