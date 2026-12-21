import Langlands.Endoscopy.Weighted.ToralDeterminant
import Langlands.Endoscopy.Weighted.LeviLatticeActualProof
import Langlands.GroupScheme.Lie.AbelianLieReductiveTorus
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.TorusElementCentralizer
import Langlands.GroupScheme.Lie.TorusAdjointRootData
import Langlands.GroupScheme.Dynamic.RootSystemDeterminantRestriction
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.TangentImageBaseChange
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Torus.WeightSpaceScalarExtension
import Langlands.GroupScheme.Torus.WeightRestriction

/-! # Opposite determinants for a toral Lie vector -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RadicalOpposition

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie TensorProduct

universe u
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

section Linear
variable {k K V W : Type*} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module K W]

/-- An operator acting by scalars on a spanning family is invertible on its image. -/
private theorem det_nonzero [FiniteDimensional K W] (A : Module.End K W)
    {I : Type*} (U : I → Submodule K W) (ht : iSup U = ⊤) (d : I → K)
    (hd : ∀ i x, x ∈ U i → A x = d i • x) : detModuloKernel A ≠ 0 := by
  let f := A.rangeRestrict ∘ₗ A.range.subtype
  have hr : A.range ≤ A.range.map A := by
    conv_lhs => rw [LinearMap.range_eq_map, ← ht, Submodule.map_iSup]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : d i = 0
    · rw [hd i x hx, h, zero_smul]
      exact Submodule.zero_mem _
    exact ⟨x, ⟨(d i)⁻¹ • x, by rw [map_smul, hd i x hx, inv_smul_smul₀ h]⟩, rfl⟩
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨y, hy, he⟩ := hr x.property
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩
  have hu := (Module.End.isUnit_iff f).mpr ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
  have hq : Function.Surjective A.rangeRestrict := LinearMap.surjective_rangeRestrict _
  rw [show detModuloKernel A = LinearMap.det f from
    detModuloKernel_factor A.range.subtype A.rangeRestrict Subtype.val_injective hq]
  exact ((LinearMap.isUnit_iff_isUnit_det f).mp hu).ne_zero

/-- Exchange the weight spaces by any chosen equivalences between opposite weights. -/
private theorem reverse_weights [FiniteDimensional K W] {I : Type*} [AddCommGroup I]
    [DecidableEq I] (U : I → Submodule K W) (hU : DirectSum.IsInternal U)
    (e : ∀ i, U i ≃ₗ[K] U (-i)) (A : Module.End K W) (d : I → K)
    (hd : ∀ i x, x ∈ U i → A x = d i • x) (hneg : ∀ i, d (-i) = -d i) :
    ∃ S : W ≃ₗ[K] W, (∀ i, (U i).map S.toLinearMap = U (-i)) ∧
      ∀ x, A (S x) = -S (A x) := by
  let := hU.chooseDecomposition
  let f : Module.End K W := (DirectSum.toModule K I W
    (fun i => (U (-i)).subtype ∘ₗ (e i).toLinearMap)) ∘ₗ (DirectSum.decomposeLinearEquiv U).toLinearMap
  have hf (i : I) (x : U i) : f x = (e i x : W) := by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe,
      DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof, Submodule.subtype_apply]
  have hm (i : I) : (U i).map f = U (-i) := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [hf i ⟨x, hx⟩]
      exact Subtype.coe_prop _
    · intro x hx
      obtain ⟨y, hy⟩ := (e i).surjective ⟨x, hx⟩
      exact ⟨y, y.property, (hf i y).trans (congrArg Subtype.val hy)⟩
  have hs : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hU.submodule_iSup_eq_top]
    refine iSup_le fun i => ?_
    have hi := hm (-i)
    rw [neg_neg] at hi
    rw [← hi]
    rintro _ ⟨x, _, rfl⟩
    exact LinearMap.mem_range_self f x
  refine ⟨LinearEquiv.ofBijective f ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩, hm, ?_⟩
  have he : A ∘ₗ f = -(f ∘ₗ A) := by
    apply DirectSum.decompose_lhom_ext U
    intro i
    refine LinearMap.ext fun x => ?_
    change A (f x) = -f (A x)
    rw [hd i x x.property, map_smul, hf i x, hd (-i) _ (e i x).property, hneg, neg_smul]
  exact fun x => LinearMap.congr_fun he x

/-- A conjugacy reversing the sign after scalar extension compares the original determinants. -/
private theorem det_opposite [FiniteDimensional k V] (A : Module.End k V)
    (N M : Submodule k V) (hn : ∀ x ∈ N, A x ∈ N) (hm : ∀ x ∈ M, A x ∈ M)
    (E : K ⊗[k] V ≃ₗ[K] W) (B : Module.End K W)
    (hE : ∀ x, B (E x) = E (A.baseChange K x))
    (S : W ≃ₗ[K] W) (hS : ∀ x, B (S x) = -S (B x))
    (hmap : ((N.baseChange K).map E.toLinearMap).map S.toLinearMap =
      (M.baseChange K).map E.toLinearMap) :
    LinearMap.det (A.restrict hm) = (-1) ^ Module.finrank k N * LinearMap.det (A.restrict hn) := by
  let P := E.trans (S.trans E.symm)
  have hp : (N.baseChange K).map P.toLinearMap = M.baseChange K := by
    apply Submodule.map_injective_of_injective E.injective
    rw [← hmap, ← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    ext x
    simp [P]
  have hP (x) : A.baseChange K (P x) = -P (A.baseChange K x) := by
    apply E.injective
    rw [← hE, map_neg]
    simp only [P, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hS, hE]
  let D := (Submodule.toBaseChange.toLinearEquiv K N).trans
    (((P.submoduleMap (N.baseChange K)).trans (LinearEquiv.ofEq _ _ hp)).trans
      (Submodule.toBaseChange.toLinearEquiv K M).symm)
  have hd (x : K ⊗[k] N) : M.subtype.baseChange K (D x) = P (N.subtype.baseChange K x) := by
    change Subtype.val (Submodule.toBaseChange.toLinearEquiv K M (D x)) = _
    simp only [D, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply]
    rfl
  have ha (U : Submodule k V) (hu : ∀ x ∈ U, A x ∈ U) (x : K ⊗[k] U) :
      U.subtype.baseChange K ((A.restrict hu).baseChange K x) =
      A.baseChange K (U.subtype.baseChange K x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a y => rfl
  have hc : (A.restrict hm).baseChange K = D.toLinearMap ∘ₗ
      (-((A.restrict hn).baseChange K)) ∘ₗ D.symm.toLinearMap := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := D.surjective y
    apply (show Function.Injective (M.subtype.baseChange K) from
      Module.Flat.lTensor_preserves_injective_linearMap _ M.injective_subtype)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.neg_apply, map_neg, ha, hd, hP]
  apply (algebraMap k K).injective
  rw [← LinearMap.det_baseChange, hc, LinearMap.det_conj, ← neg_one_smul K ((A.restrict hn).baseChange K),
    LinearMap.det_smul, Module.finrank_baseChange, LinearMap.det_baseChange,
    map_mul, map_pow, map_neg, map_one]

end Linear

section Groups
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "𝔤" => Additive (lieKernel G k)

/-- On a split maximal torus the adjoint eigenvalues are the differentials of the
characters, and opposite characters have opposite differentials. -/
private theorem split_opposition [IsAffineHom T.toGrp.X.hom] (j : T.toGrp ⟶ G)
    (hG : IsConnectedReductive G) (hj : IsMaximalTorus j) (hT : IsSplitTorus T.toGrp)
    (Z : 𝔤) (hZ : Z ∈ LinearMap.range (Lie.targetMapLinear j k)) :
    detModuloKernel (LieAlgebra.ad k 𝔤 Z) ≠ 0 ∧
    ∃ S : 𝔤 ≃ₗ[k] 𝔤, (∀ α, (weightSpace j α).map S.toLinearMap = weightSpace j (-α)) ∧
      ∀ x, ⁅Z, S x⁆ = -S ⁅Z, x⁆ := by
  classical
  have : IsClosedImmersion j.hom.hom.left := hj.2.1
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  let Y : LieHom.range (Lie.targetMapLieHom j k) := ⟨Z, hZ⟩
  let d := fun α => Lie.torusWeightDifferential j α Y
  have hd (α) (x : 𝔤) (hx : x ∈ weightSpace j α) :
      LieAlgebra.ad k 𝔤 Z x = d α • x :=
    (LieModule.mem_weightSpace _ _).mp
      (Lie.mem_adjointWeightSpace_of_mem_torusWeightSpace j hx) Y
  have hneg (α) : d (-α) = -d α := by
    unfold d
    rw [Lie.torusWeightDifferential_neg]
    rfl
  have hU := isInternal_weightSpace_of_isSplitTorus k G T hT j
  have hr := relativeRootSystem k G hG T j (hj.isMaximalSplitTorus hT)
  exact ⟨det_nonzero _ _ hU.submodule_iSup_eq_top d hd,
    reverse_weights (K := k) (W := 𝔤) _ hU (hr.negWeightSpaceEquiv hT) _ d hd hneg⟩

/-- Reversing all torus weights reverses the weights after restriction as well. -/
private theorem map_restricted_weights {A : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus T.toGrp) (hA : IsSplitTorus A.toGrp) (f : A ⟶ T) (j : T.toGrp ⟶ G)
    (S : 𝔤 ≃ₗ[k] 𝔤) (hS : ∀ α, (weightSpace j α).map S.toLinearMap = weightSpace j (-α))
    (β : characterLattice A) :
    (weightSpace (CommGroupScheme.groupHom f ≫ j) β).map S.toLinearMap =
      weightSpace (CommGroupScheme.groupHom f ≫ j) (-β) := by
  rw [weightSpace_comp_eq_iSup hT hA f j, weightSpace_comp_eq_iSup hT hA f j,
    Submodule.map_iSup]
  apply le_antisymm
  · refine iSup_le fun χ => ?_
    rw [hS]
    exact le_iSup_of_le ⟨-χ.val, by rw [Preadditive.comp_neg, χ.property]⟩ le_rfl
  · refine iSup_le fun χ => ?_
    refine le_iSup_of_le ⟨-χ.val, by rw [Preadditive.comp_neg, χ.property, neg_neg]⟩ ?_
    simp only [hS, neg_neg, le_refl]

open LeviLatticeActual
section Extension
variable {K : Type u} [Field K] [Algebra k K]
local notation "b" => algebraBaseMap k K
local notation "G_K" => Functor.obj (GroupScheme.baseChange b) G

local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom b)
  infer_instance

local instance : LocallyOfFiniteType (G_K).X.hom := by
  change LocallyOfFiniteType (pullback.snd G.X.hom b)
  infer_instance

private theorem ad_extend (Z : 𝔤) (x : K ⊗[k] 𝔤) :
    LieAlgebra.ad K _ (Lie.schemeScalarExtension (K := K) G (1 ⊗ₜ[k] Z))
        (Lie.schemeScalarExtension G x) =
      Lie.schemeScalarExtension G ((LieAlgebra.ad k 𝔤 Z).baseChange K x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y =>
    simp only [Lie.schemeScalarExtension_tmul, LinearMap.baseChange_tmul, LieAlgebra.ad_apply,
      one_smul, lie_smul, Lie.lieKernelMapLinear_lie]
    exact congrArg (a • ·) ((Lie.kernelBaseChangeLieEquiv k K G).symm.map_lie _ _).symm

private theorem map_sums (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (S : Additive (lieKernel G_K K) ≃ₗ[K] Additive (lieKernel G_K K))
    (hS : ∀ α : characterLattice ((CommGroupScheme.baseChange b).obj (Gm (Spec (CommRingCat.of k)))),
      (weightSpace ((GroupScheme.baseChange b).map ν) α).map S.toLinearMap =
        weightSpace ((GroupScheme.baseChange b).map ν) (-α)) :
    (((positiveWeights ν).baseChange K).map (Lie.schemeScalarExtension (K := K) G).toLinearMap).map
        S.toLinearMap =
      ((negativeWeights ν).baseChange K).map (Lie.schemeScalarExtension (K := K) G).toLinearMap := by
  have h (U : Submodule k 𝔤) :
      (U.baseChange K).map (Lie.schemeScalarExtension (K := K) G).toLinearMap =
        RelativeRoot.extendedLieSubmodule (K := K) G U := by
    simp only [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe,
      Set.image_image, RelativeRoot.extendedLieSubmodule]
    rfl
  rw [h, h, positiveWeights, negativeWeights, RelativeRoot.extendedLieSubmodule_iSup,
    RelativeRoot.extendedLieSubmodule_iSup, Submodule.map_iSup]
  apply iSup_congr
  intro n
  rw [← h, ← h, map_weightSpace_baseChange isSplitTorus_gm,
    map_weightSpace_baseChange isSplitTorus_gm, hS, Gm.powerHom_apply, Gm.powerHom_apply,
    neg_smul, map_neg]

/-- Compute the nonvanishing and the opposite determinant identity after extension
of scalars to a field splitting the common maximal torus. -/
private theorem toral_det (K : Type u) [Field K] [Algebra k K] [IsSepClosed K]
    [IsAffineHom T.toGrp.X.hom] (j : T.toGrp ⟶ G) (hG : IsConnectedReductive G) (hj : IsMaximalTorus j)
    (f : Gm (Spec (CommRingCat.of k)) ⟶ T) (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (hf : CommGroupScheme.groupHom f ≫ j = ν)
    (Z : 𝔤) (hZ : Z ∈ LinearMap.range (Lie.targetMapLinear j k))
    (hn : ∀ x ∈ positiveWeights ν, LieAlgebra.ad k 𝔤 Z x ∈ positiveWeights ν)
    (hm : ∀ x ∈ negativeWeights ν, LieAlgebra.ad k 𝔤 Z x ∈ negativeWeights ν) :
    detModuloKernel (LieAlgebra.ad k 𝔤 Z) ≠ 0 ∧
      LinearMap.det ((LieAlgebra.ad k 𝔤 Z).restrict hm) =
        (-1) ^ Module.finrank k (positiveWeights ν) *
          LinearMap.det ((LieAlgebra.ad k 𝔤 Z).restrict hn) := by
  classical
  let b' := algebraBaseMap k K
  let E := Lie.schemeScalarExtension (K := K) G
  let Z' := E (1 ⊗ₜ[k] Z)
  let j' : ((CommGroupScheme.baseChange b').obj T).toGrp ⟶ (GroupScheme.baseChange b').obj G :=
    (GroupScheme.baseChange b').map j
  let : Smooth G.X.hom := hG.smooth
  let : Smooth T.toGrp.X.hom := hj.1.smooth
  have hG' : IsConnectedReductive ((GroupScheme.baseChange b').obj G) :=
    connectedReductiveFieldExtensionStatement k K G hG
  have hj' : IsMaximalTorus j' := (maximalTorusBaseChange k K G T j hj.1 hj.2.1).mp hj
  have hT' : IsSplitTorus ((CommGroupScheme.baseChange b').obj T).toGrp :=
    toriAreSplit_of_isSepClosed K _ hj'.1
  let : IsAffineHom ((CommGroupScheme.baseChange b').obj T).toGrp.X.hom := hT'.isAffineHom
  have hZ' : Z' ∈ LinearMap.range (Lie.targetMapLinear j' K) := by
    obtain ⟨y, hy⟩ := hZ
    exact ⟨Lie.schemeScalarExtension T.toGrp (1 ⊗ₜ[k] y),
      (Lie.targetMapLinear_schemeScalarExtension_one_tmul j y).trans (by rw [hy])⟩
  obtain ⟨hdet, S, hS, hs⟩ := split_opposition j' hG' hj' hT' Z' hZ'
  let A := LieAlgebra.ad k 𝔤 Z
  let B := LieAlgebra.ad K _ Z'
  have hE : ∀ x, B (E x) = E (A.baseChange K x) := ad_extend Z
  constructor
  · have he : B = E.toLinearMap ∘ₗ A.baseChange K ∘ₗ E.symm.toLinearMap := by
      refine LinearMap.ext fun y => ?_
      obtain ⟨x, rfl⟩ := E.surjective y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hE]
    change detModuloKernel B ≠ 0 at hdet
    rw [he, LeviDiscriminant.detModuloKernel_conj, detModuloKernel_baseChange] at hdet
    exact fun h0 => hdet (by rw [show detModuloKernel A = 0 from h0, map_zero])
  · refine det_opposite A _ _ hn hm E B hE S hs (map_sums ν S ?_)
    intro α
    rw [← hf, Functor.map_comp]
    exact map_restricted_weights hT' (isSplitTorus_gm.baseChange b')
      ((CommGroupScheme.baseChange b').map f) j' S hS α

end Extension

/-- The cocharacter fixes the vector, so it factors through the representing
maximal torus. Its centralizer then contains the whole torus and hence the
kernel of the adjoint operator. -/
theorem centralizer_det (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    (j : T.toGrp ⟶ G) (hG : IsConnectedReductive G) (hj : IsMaximalTorus j)
    (Z : 𝔤) (hz : Z ∈ weightSpace ν 0)
    (hr : (Lie.elementCentralizer G Z.toMul).IsRepresentedBy j)
    (hn : ∀ x ∈ positiveWeights ν, LieAlgebra.ad k 𝔤 Z x ∈ positiveWeights ν)
    (hm : ∀ x ∈ negativeWeights ν, LieAlgebra.ad k 𝔤 Z x ∈ negativeWeights ν) :
    (∀ y : 𝔤, ⁅Z, y⁆ = 0 → y ∈ weightSpace ν 0) ∧
    lieDiscriminant k Z ≠ 0 ∧
      LinearMap.det ((LieAlgebra.ad k 𝔤 Z).restrict hm) =
        (-1) ^ Module.finrank k (positiveWeights ν) *
          LinearMap.det ((LieAlgebra.ad k 𝔤 Z).restrict hn) := by
  have : IsClosedImmersion j.hom.hom.left := hj.2.1
  have : IsAffineHom T.toGrp.X.hom := by rw [← j.hom.hom.w]; infer_instance
  have hν := (Lie.range_le_elementCentralizer_iff_weightSpace_zero ν Z.toMul).mpr hz
  let f := hr.factorHom ν hν
  have hf : f ≫ j = ν := hr.factorHom_comp ν hν
  have hZ : Z ∈ LinearMap.range (Lie.targetMapLinear j k) := by
    rw [← SubgroupFunctor.lie_eq_range _ _ j hr]
    exact Lie.mem_elementCentralizerLie_self Z.toMul
  refine ⟨?_, toral_det (AlgebraicClosure k) j hG hj (Additive.ofMul f) ν hf Z hZ hn hm⟩
  intro y hy
  have hsub := range_le_torusCentralizer_of_factor ν j f hf
  rw [hr.2] at hsub
  have h := Lie.mem_elementCentralizerLie_of_lie_eq_zero G Z y hy
  rw [← Lie.torusCentralizerLie_eq_weightSpace_zero ν]
  exact SubgroupFunctor.lie_mono k hsub h

end Groups

open LeviDiscriminant

/-- Block factorization of the discriminant, assuming the signed equality of
opposite determinants. No bilinear pairing on the two summands is required. -/
theorem factor {F : Type*} [Field F] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra F 𝔤]
    [FiniteDimensional F 𝔤] {𝔩 : Type*} [LieRing 𝔩] [LieAlgebra F 𝔩]
    (e : 𝔩 →ₗ⁅F⁆ 𝔤) (n nBar : Submodule F 𝔤) (he : Function.Injective e)
    (hcompl : IsCompl (LinearMap.range (e : 𝔩 →ₗ[F] 𝔤)) (n ⊔ nBar)) (hdisj : Disjoint n nBar)
    (z : 𝔩) (hker : ∀ y : 𝔤, ⁅e z, y⁆ = 0 → y ∈ LinearMap.range (e : 𝔩 →ₗ[F] 𝔤))
    (hn : ∀ N ∈ n, LieAlgebra.ad F 𝔤 (e z) N ∈ n)
    (hnBar : ∀ N ∈ nBar, LieAlgebra.ad F 𝔤 (e z) N ∈ nBar)
    (hdual : LinearMap.det ((LieAlgebra.ad F 𝔤 (e z)).restrict hnBar) =
      (-1) ^ Module.finrank F n * LinearMap.det ((LieAlgebra.ad F 𝔤 (e z)).restrict hn)) :
    lieDiscriminant F (e z) = lieDiscriminant F z * (-1) ^ Module.finrank F n *
      LinearMap.det ((LieAlgebra.ad F 𝔤 (e z)).restrict hn) ^ 2 ∧
    ∀ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
      lieDiscriminantFactor F (e z) = lieDiscriminantFactor F z *
        LocalField.residueNormalizedAbsoluteValue F
          (LinearMap.det ((LieAlgebra.ad F 𝔤 (e z)).restrict hn)) := by
  have : FiniteDimensional F 𝔩 := FiniteDimensional.of_injective (e : 𝔩 →ₗ[F] 𝔤) he
  set A := LieAlgebra.ad F 𝔤 (e z) with hA
  set R := LinearMap.range (e : 𝔩 →ₗ[F] 𝔤) with hR
  let Al : Module.End F 𝔩 := LieAlgebra.ad F 𝔩 z
  let An := A.restrict hn
  let Av := A.restrict hnBar
  let j : 𝔩 × (n × nBar) →ₗ[F] 𝔤 := (e : 𝔩 →ₗ[F] 𝔤).coprod (n.subtype.coprod nBar.subtype)
  have hj : Function.Bijective j := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨a, b, c⟩ h
      change e a + ((b : 𝔤) + c) = 0 at h
      have hbc : (b : 𝔤) + c ∈ n ⊔ nBar := Submodule.add_mem_sup b.2 c.2
      have ha : e a = 0 := by
        have h' : e a = -((b : 𝔤) + c) := eq_neg_of_add_eq_zero_left h
        refine (Submodule.disjoint_def.mp hcompl.disjoint) _ (LinearMap.mem_range_self _ a) ?_
        rw [h']
        exact (n ⊔ nBar).neg_mem hbc
      rw [ha, zero_add] at h
      have hb : (b : 𝔤) = 0 := by
        refine (Submodule.disjoint_def.mp hdisj) _ b.2 ?_
        rw [eq_neg_of_add_eq_zero_left h]
        exact nBar.neg_mem c.2
      rw [hb, zero_add] at h
      exact Prod.ext (he (ha.trans (map_zero e).symm))
        (Prod.ext (Subtype.ext hb) (Subtype.ext h))
    · intro y
      have hy : y ∈ R ⊔ (n ⊔ nBar) := by
        rw [hcompl.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨y₁, hy₁, s', hs, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hy₁
      obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hs
      exact ⟨(a, ⟨b, hb⟩, ⟨c, hc⟩), rfl⟩
  let E := LinearEquiv.ofBijective j hj
  have hconj : A = (E : _ →ₗ[F] 𝔤) ∘ₗ (Al.prodMap (An.prodMap Av)) ∘ₗ
      (E.symm : 𝔤 →ₗ[F] _) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨⟨a, b, c⟩, rfl⟩ := E.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change A (e a + ((b : 𝔤) + c)) = e (Al a) + (((An b : n) : 𝔤) + ((Av c : nBar) : 𝔤))
    rw [map_add, map_add]
    congr 1
    change ⁅e z, e a⁆ = e ⁅z, a⁆
    exact (e.map_lie z a).symm
  have hinj : Function.Injective (An.prodMap Av) := by
    have key : ∀ y ∈ n ⊔ nBar, A y = 0 → y = 0 := fun y hy hAy =>
      (Submodule.disjoint_def.mp hcompl.disjoint) y (hker y hAy) hy
    rw [injective_iff_map_eq_zero]
    rintro ⟨b, c⟩ h
    simp only [LinearMap.prodMap_apply, Prod.mk_eq_zero] at h
    have hb : (b : 𝔤) = 0 :=
      key b (Submodule.mem_sup_left b.2) (congrArg Subtype.val h.1)
    have hc : (c : 𝔤) = 0 :=
      key c (Submodule.mem_sup_right c.2) (congrArg Subtype.val h.2)
    exact Prod.ext (Subtype.ext hb) (Subtype.ext hc)
  have hdisc : lieDiscriminant F (e z) =
      lieDiscriminant F z * LinearMap.det An * LinearMap.det Av := by
    change detModuloKernel A = detModuloKernel Al * _ * _
    rw [hconj, detModuloKernel_conj, detModuloKernel_prodMap _ _ hinj,
      LinearMap.det_prodMap, mul_assoc]
  change LinearMap.det Av = (-1) ^ Module.finrank F n * LinearMap.det An at hdual
  have h1 : lieDiscriminant F (e z) =
      lieDiscriminant F z * (-1) ^ Module.finrank F n * LinearMap.det An ^ 2 := by
    rw [hdisc, hdual]
    ring
  refine ⟨h1, ?_⟩
  intro _ _ _
  unfold lieDiscriminantFactor
  rw [h1, map_mul, map_mul, map_pow, map_pow, AbsoluteValue.map_neg, map_one, one_pow,
    mul_one, Real.sqrt_mul (AbsoluteValue.nonneg _ _),
    Real.sqrt_sq (AbsoluteValue.nonneg _ _)]

end Langlands.Endoscopy.Weighted.RadicalOpposition
