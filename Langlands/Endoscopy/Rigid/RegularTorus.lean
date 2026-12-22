import Langlands.GroupScheme.Torus.FiniteGaloisCharacterDescent
import Langlands.Endoscopy.Rigid.IsocrystalTorus
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.Algebra.FiniteGaloisOrbits
import Mathlib.FieldTheory.Galois.Infinite

/-! # Lifting a cocharacter to a torus with regular Galois action -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open AlgebraicFundamentalGroup TorusPointsTensorGalois LocalDuality
open Langlands.Algebra.SeparableTensor Langlands.Algebra.FiniteGaloisOrbits

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T S : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem transport_comp (σ : K ≃ₐ[F] K) (f : baseChanged F K T ⟶ baseChanged F K S)
    (ν : Ylat F K T) :
    torusAction F K S σ (ν ≫ f) = torusAction F K T σ ν ≫ galoisHomTransport σ f := by
  unfold galoisHomTransport
  apply congrArg Additive.ofMul (α := ((Gm (Spec (CommRingCat.of K))).toGrp ⟶
      (baseChanged F K S).toGrp))
  change transportCocharacter (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) S.toGrp (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom f) =
    transportCocharacter (algebraBaseMap F K) (galoisBaseMap F K σ)
      (galoisBaseMap_over F K σ) T.toGrp (CommGroupScheme.groupHom ν) ≫ _
  simp only [transportCocharacter, Functor.map_comp, Category.assoc, toMul_ofMul, Iso.hom_inv_id_assoc]

variable [IsSepClosure F K]

/-- A Galois equivariant linear map of geometric cocharacter lattices comes from a
homomorphism of tori over the base field. -/
theorem exists_hom_of_latticeMap (hT : IsTorus T.toGrp) (hS : IsTorus S.toGrp)
    (l : Ylat F K T →ₗ[ℤ] Ylat F K S)
    (hl : ∀ (σ : K ≃ₐ[F] K) (x : Ylat F K T),
      l (torusAction F K T σ x) = torusAction F K S σ (l x)) :
    ∃ p : T ⟶ S, latticeMap (K := K) p = l := by
  let : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  let : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hS
  let : IsAffineHom T.toGrp.X.hom := isAffineHom_of_isAffine _
  let : IsAffineHom S.toGrp.X.hom := isAffineHom_of_isAffine _
  have ht := isSplitTorus_baseChange_of_isSepClosure (E := K) T hT
  obtain ⟨f, hf⟩ := ht.exists_hom_of_cocharacterMap l
  suffices ∃ p : T.toGrp ⟶ S.toGrp, (GroupScheme.baseChange (algebraBaseMap F K)).map p =
      CommGroupScheme.groupHom f by
    obtain ⟨p, hp⟩ := this
    refine ⟨Additive.ofMul p, LinearMap.ext fun x => ?_⟩
    have he : (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (Additive.ofMul p : T ⟶ S) = f := congrArg Additive.ofMul hp
    change x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (Additive.ofMul p : T ⟶ S) = l x
    rw [he]
    exact hf x
  apply Descent.GaloisHom.exists_hom
  intro σ
  rw [← Iso.inv_comp_eq]
  apply (show Function.Injective (@Additive.ofMul ( (baseChanged F K T).toGrp ⟶
    (baseChanged F K S).toGrp)) from fun _ _ h => congrArg Additive.toMul h)
  apply ht.hom_ext_of_cocharacters_over_field
  intro x
  obtain ⟨x, rfl⟩ := (Representation.apply_bijective (torusAction F K T) σ).2 x
  change torusAction F K T σ x ≫ galoisHomTransport σ f = torusAction F K T σ x ≫ f
  rw [← transport_comp σ f, hf, ← hl]
  exact (hf _).symm

variable (N : OpenNormalSubgroup (K ≃ₐ[F] K))

private theorem fixing_level : (IntermediateField.fixedField N.toSubgroup).fixingSubgroup =
    N.toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨N.toSubgroup,
    Subgroup.isClosed_of_isOpen _ N.toOpenSubgroup.isOpen⟩

private theorem restriction_eq (σ τ : K ≃ₐ[F] K) :
    Langlands.Algebra.FiniteGaloisOrbits.restriction F K N.toSubgroup σ = Langlands.Algebra.FiniteGaloisOrbits.restriction F K N.toSubgroup τ ↔
      σ⁻¹ * τ ∈ N.toSubgroup := by
  conv_rhs => rw [← fixing_level N, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    change σ.symm (τ x) = x
    apply σ.injective
    have he := DFunLike.congr_fun h (⟨x, hx⟩ : IntermediateField.fixedField N.toSubgroup)
    change σ x = τ x at he
    simpa only [AlgEquiv.apply_symm_apply] using he.symm
  · intro h
    ext x
    change σ (x : K) = τ (x : K)
    have hx := congrArg σ (h x x.property)
    change σ (σ.symm (τ x)) = σ x at hx
    simpa only [AlgEquiv.apply_symm_apply] using hx.symm

private def levelEmbeddings : (Level.ofSubgroup N).Quot ≃
    (IntermediateField.fixedField N.toSubgroup →ₐ[F] K) :=
  Equiv.ofBijective
    (Quotient.lift (Langlands.Algebra.FiniteGaloisOrbits.restriction F K N.toSubgroup) (fun σ τ h =>
      (restriction_eq N σ τ).mpr ((QuotientGroup.leftRel_apply).mp h)))
    ⟨by
      intro a b
      induction a using Quotient.inductionOn with
      | h σ =>
        induction b using Quotient.inductionOn with
        | h τ =>
          intro h
          exact Quotient.sound ((QuotientGroup.leftRel_apply).mpr
            ((restriction_eq N σ τ).mp h)),
      fun τ => by
        obtain ⟨σ, hσ⟩ := restriction_surjective F K N.toSubgroup τ
        exact ⟨QuotientGroup.mk σ, hσ⟩⟩

/-- The induced torus for the fixed field has a basis permuted by the regular action. -/
theorem exists_regularTorus :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F)))
      (b : Module.Basis (Level.ofSubgroup N).Quot ℤ (Ylat F K T)), IsTorus T.toGrp ∧
        ∀ (σ : K ≃ₐ[F] K) (a : (Level.ofSubgroup N).Quot),
          torusAction F K T σ (b a) = b (σ • a) := by
  classical
  let L := IntermediateField.fixedField N.toSubgroup
  have : FiniteDimensional F L := by
    apply (InfiniteGalois.isOpen_iff_finite L).mp
    rw [show L.fixingSubgroup = N.toSubgroup from fixing_level N]
    exact N.toOpenSubgroup.isOpen
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let T := WeilGm.commGroupScheme (CommRingCat.of F) L
  let e := WeilGm.separableEmbeddingCocharacterEquiv F L K (WeilGm.separable_minpoly_splits F L K)
  let b := ((Pi.basisFun ℤ (L →ₐ[F] K)).map e.symm.toIntLinearEquiv).reindex
    (levelEmbeddings N).symm
  refine ⟨T, b, WeilGm.isTorus_of_finite_separable F L, ?_⟩
  have hb (a : (Level.ofSubgroup N).Quot) : e (b a) = Pi.single (levelEmbeddings N a) 1 := by
    funext t
    simp [b]
    rfl
  intro σ a
  apply e.injective
  rw [hb]
  change e (cocharacterLattice.galoisRepresentation F K T σ (b a)) = _
  rw [show e _ = _ from WeilGm.separableEmbeddingCocharacterEquiv_galoisRepresentation
    F L K (WeilGm.separable_minpoly_splits F L K) σ (b a)]
  change embeddingPermutationRepresentation F L K σ (e (b a)) = _
  rw [hb]
  have h : levelEmbeddings N (σ • a) = embeddingPermutation F L K σ (levelEmbeddings N a) := by
    induction a using Quotient.inductionOn with | h τ => rfl
  rw [h]
  funext τ
  change (Pi.single (levelEmbeddings N a) 1 : (L →ₐ[F] K) → ℤ) ((embeddingPermutation F L K σ).symm τ) = _
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

/-- The action on cocharacters at a splitting level depends only on the coset. -/
theorem SplitsAt.congr {N : OpenNormalSubgroup (K ≃ₐ[F] K)} (hs : SplitsAt S N)
    {σ τ : K ≃ₐ[F] K} (he : (QuotientGroup.mk σ : (Level.ofSubgroup N).Quot) =
      QuotientGroup.mk τ) (y : Ylat F K S) :
    torusAction F K S σ y = torusAction F K S τ y := by
  have hm := hs (σ⁻¹ * τ) (QuotientGroup.eq.mp he) y
  have ha := congrArg (torusAction F K S σ) hm.symm
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] using ha

/-- A cocharacter lifts along a morphism from an induced torus for the given level. -/
theorem regularTorusLift (hS : IsTorus S.toGrp) (N : OpenNormalSubgroup (K ≃ₐ[F] K))
    (hs : SplitsAt S N) (y : Ylat F K S) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (p : T ⟶ S)
      (b : Module.Basis (Level.ofSubgroup N).Quot ℤ (Ylat F K T)),
      IsTorus T.toGrp ∧ SplitsAt T N ∧
      (∀ (σ : K ≃ₐ[F] K) (a : (Level.ofSubgroup N).Quot),
        torusAction F K T σ (b a) = b (σ • a)) ∧ latticeMap p (b 1) = y := by
  obtain ⟨T, b, hT, hb⟩ := exists_regularTorus N
  let l := b.constr ℤ (fun a => torusAction F K S (Quotient.out a) y)
  have hl (σ : K ≃ₐ[F] K) : l.comp (torusAction F K T σ) = (torusAction F K S σ).comp l := by
    apply b.ext
    intro a
    simp only [l, LinearMap.comp_apply, hb, Module.Basis.constr_basis, ← Module.End.mul_apply,
      ← map_mul]
    apply hs.congr
    have hq (c : (Level.ofSubgroup N).Quot) : QuotientGroup.mk (Quotient.out c) = c :=
      Quotient.out_eq' c
    rw [hq, QuotientGroup.mk_mul, hq]
    rfl
  obtain ⟨p, hp⟩ := exists_hom_of_latticeMap hT hS l (fun σ => LinearMap.congr_fun (hl σ))
  refine ⟨T, p, b, hT, ?_, hb, ?_⟩
  · intro σ hσ x
    have he : torusAction F K T σ = LinearMap.id := by
      apply b.ext
      intro a
      rw [hb, LinearMap.id_apply]
      change b ((QuotientGroup.mk σ : (Level.ofSubgroup N).Quot) * a) = b a
      have hm : (QuotientGroup.mk σ : (Level.ofSubgroup N).Quot) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hσ
      rw [hm, one_mul]
    rw [he, LinearMap.id_apply]
  · rw [hp, show l (b 1) = _ from b.constr_basis ℤ _ 1]
    exact hs _ ((QuotientGroup.eq_one_iff _).mp (Quotient.out_eq' (1 : (Level.ofSubgroup N).Quot))) _

/-- On the regular lattice, the norm sends each basis vector to their sum. -/
theorem cocharacterNorm_regular (b : Module.Basis (Level.ofSubgroup N).Quot ℤ (Ylat F K T))
    (hb : ∀ (σ : K ≃ₐ[F] K) (a : (Level.ofSubgroup N).Quot),
      torusAction F K T σ (b a) = b (σ • a)) (a : (Level.ofSubgroup N).Quot) :
    cocharacterNorm N (b a) = ∑ i, b i := by
  unfold cocharacterNorm
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp (Equiv.mulRight a) b)
  rw [hb]
  change b ((QuotientGroup.mk (Quotient.out i) : (Level.ofSubgroup N).Quot) * a) = b (i * a)
  rw [show (QuotientGroup.mk (Quotient.out i) : (Level.ofSubgroup N).Quot) = i from
    Quotient.out_eq' i]

/-- A regular lattice has trivial negative first Tate cohomology. -/
theorem mem_augmentationImage_of_regular (b : Module.Basis (Level.ofSubgroup N).Quot ℤ (Ylat F K T))
    (hb : ∀ (σ : K ≃ₐ[F] K) (a : (Level.ofSubgroup N).Quot),
      torusAction F K T σ (b a) = b (σ • a)) (z : Ylat F K T) (hz : cocharacterNorm N z = 0) :
    z ∈ augmentationImage (K := K) (𝟙 T) := by
  classical
  let norm : Ylat F K T →ₗ[ℤ] Ylat F K T :=
    ∑ i : (Level.ofSubgroup N).Quot, torusAction F K T (Quotient.out i)
  have hn (x : Ylat F K T) : norm x = cocharacterNorm N x := by
    simp only [norm, LinearMap.sum_apply, cocharacterNorm]
  have hsum : ∑ i, b.repr z i = 0 := by
    have he : b.coord 1 (norm (∑ i, b.repr z i • b i)) = 0 := by
      rw [b.sum_repr, hn, hz, map_zero]
    have h1 : b.coord 1 (∑ i, b i) = 1 := by
      simp [map_sum, Module.Basis.coord_apply, Finsupp.single_apply]
    have hc (i) : b.coord 1 (norm (b i)) = 1 := by
      rw [hn, cocharacterNorm_regular N b hb, h1]
    simpa only [map_sum, map_smul, hc, smul_eq_mul, mul_one] using he
  have hd (i : (Level.ofSubgroup N).Quot) : b i - b 1 ∈ augmentationImage (K := K) (𝟙 T) := by
    apply Submodule.subset_span
    refine ⟨Quotient.out i, b 1, ?_⟩
    have hid : latticeMap (K := K) (𝟙 T) (b 1) = b 1 := by
      change b 1 ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (𝟙 T) = b 1
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [hid, hb]
    change b i - b 1 = b ((QuotientGroup.mk (Quotient.out i) : (Level.ofSubgroup N).Quot) * 1) - b 1
    rw [mul_one, show (QuotientGroup.mk (Quotient.out i) : (Level.ofSubgroup N).Quot) = i from
      Quotient.out_eq' i]
  have he : ∑ i, b.repr z i • (b i - b 1) = z := by
    simp only [smul_sub, Finset.sum_sub_distrib, b.sum_repr, ← Finset.sum_smul, hsum,
      zero_smul, sub_zero]
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hd i)

end Langlands.Endoscopy.Rigid
