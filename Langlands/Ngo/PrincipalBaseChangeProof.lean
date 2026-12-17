import Langlands.Ngo.PrincipalTransport
import Langlands.Ngo.PrincipalHeightProof
import Langlands.Ngo.PrincipalTripleProof
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.ScalarExtensionBracket
import Langlands.GroupScheme.CentralIsogeny.GeometricSemisimpleKernel
import Langlands.GroupScheme.Derived.FieldBaseChangeAssembly
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import Mathlib.RingTheory.Flat.Equalizer

/-! # The principal triple under extension of the ground field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie TensorProduct

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} (q : p.BaseChange K)

/-- The correspondence of roots preserves their integral heights. -/
theorem height_baseChange (a : q.pinning.rootIndex) :
    q.pinning.base.height a = p.base.height (q.indexEquiv a) := by
  classical
  obtain ⟨c, -, -, hc⟩ := p.base.exists_root_eq_sum_int (q.indexEquiv a)
  have hroot : q.pinning.rootDatum.root a = ∑ i ∈ q.pinning.base.support,
      c (q.indexEquiv i) • q.pinning.rootDatum.root i := by
    let e := (characterLattice.congr q.torusIso).toAddMonoidHom
    have he (i : q.pinning.rootIndex) : e (q.pinning.rootDatum.root i) =
        characterLattice.baseChange (algebraBaseMap k K) p.torus (p.rootDatum.root (q.indexEquiv i)) :=
      q.root_eq i
    apply (show Function.Injective e from (characterLattice.congr q.torusIso).injective)
    rw [he, hc, map_sum, map_sum]
    symm
    refine Finset.sum_equiv q.indexEquiv q.simple_iff fun i _ => ?_
    rw [map_zsmul, map_zsmul, he]
  rw [RootPairing.Base.height_eq_sum hroot, RootPairing.Base.height_eq_sum hc]
  exact Finset.sum_equiv q.indexEquiv q.simple_iff (fun _ _ => rfl)

/-- The maximum defining the bound is preserved, even for the empty root system. -/
theorem coxeterBound_baseChange : coxeterBound q.pinning.base = coxeterBound p.base := by
  classical
  let := Fintype.ofFinite p.rootIndex
  let := Fintype.ofFinite q.pinning.rootIndex
  unfold coxeterBound
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    rw [height_baseChange q]
    exact Finset.le_sup (f := fun j => (p.base.height j + 1).toNat)
      (Finset.mem_univ (q.indexEquiv i))
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, rfl⟩ := q.indexEquiv.surjective i
    rw [← height_baseChange q]
    exact Finset.le_sup (f := fun j => (q.pinning.base.height j + 1).toNat)
      (Finset.mem_univ j)

/-- The characteristic condition is the same over both fields. -/
theorem goodCharacteristic_baseChange :
    GoodCharacteristic k p.base ↔ GoodCharacteristic K q.pinning.base := by
  rw [GoodCharacteristic, GoodCharacteristic, coxeterBound_baseChange q, Algebra.ringChar_eq k K]

set_option maxRecDepth 4096 in
/-- Lie bracket compatibility for the actual tangent map into the pullback. -/
theorem lieBaseChange_lie (p : SplitPinning G) (K : Type u) [Field K] [Algebra k K]
    (x y : Additive (lieKernel G k)) :
    p.lieBaseChange K ⁅x, y⁆ = ⁅p.lieBaseChange K x, p.lieBaseChange K y⁆ := by
  let := p.locallyOfFiniteType
  let e := (Lie.kernelScalarExtensionLieEquiv G K).trans
    (Lie.kernelBaseChangeLieEquiv k K G).symm
  change e (1 ⊗ₜ[k] ⁅x, y⁆) = ⁅e (1 ⊗ₜ[k] x), e (1 ⊗ₜ[k] y)⁆
  rw [← e.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

private theorem lieBaseChange_zero (p : SplitPinning G) (K : Type u) [Field K] [Algebra k K] :
    p.lieBaseChange K 0 = 0 := by
  let := p.locallyOfFiniteType
  rw [SplitPinning.lieBaseChange, TensorProduct.tmul_zero]
  exact (Lie.schemeScalarExtension (K := K) G).toLinearMap.toAddMonoidHom.map_zero

private theorem lieBaseChange_add (p : SplitPinning G) (K : Type u) [Field K] [Algebra k K]
    (x y : Additive (lieKernel G k)) :
    p.lieBaseChange K (x + y) = p.lieBaseChange K x + p.lieBaseChange K y := by
  let := p.locallyOfFiniteType
  rw [SplitPinning.lieBaseChange, TensorProduct.tmul_add]
  exact (Lie.schemeScalarExtension (K := K) G).toLinearMap.toAddMonoidHom.map_add _ _

private theorem lieBaseChange_neg (p : SplitPinning G) (K : Type u) [Field K] [Algebra k K]
    (x : Additive (lieKernel G k)) : p.lieBaseChange K (-x) = -p.lieBaseChange K x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← lieBaseChange_add, neg_add_cancel, lieBaseChange_zero]

/-- Extension and reindexing of the sum of pinned simple-root vectors. -/
theorem principalPlus_baseChange :
    p.lieBaseChange K (principalPlus p) = principalPlus q.pinning := by
  let := p.locallyOfFiniteType
  let e := (Lie.schemeScalarExtension (K := K) G).toLinearMap.toAddMonoidHom
  change e (1 ⊗ₜ[k] principalPlus p) = principalPlus q.pinning
  rw [principalPlus, principalPlus, TensorProduct.tmul_sum, map_sum]
  exact (Fintype.sum_equiv q.simpleEquiv _ _ q.rootVector_eq).symm

section Linear

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module K W]
    (e : K ⊗[k] V ≃ₗ[K] W)

private theorem span_image_eq_map_baseChange (U : Submodule k V) :
    Submodule.span K ((fun x => e (1 ⊗ₜ[k] x)) '' (U : Set V)) =
      (U.baseChange K).map e.toLinearMap := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span]
  change _ = Submodule.span K (e '' ((TensorProduct.mk k K V 1) '' (U : Set V)))
  rw [Set.image_image]
  rfl

/-- Flat base change of a kernel across a specified tensor comparison. -/
private theorem span_image_ker (f : V →ₗ[k] V) (g : W →ₗ[K] W)
    (hf : ∀ x, e (1 ⊗ₜ[k] f x) = g (e (1 ⊗ₜ[k] x))) :
    Submodule.span K ((fun x => e (1 ⊗ₜ[k] x)) '' (f.ker : Set V)) = g.ker := by
  have h (t : K ⊗[k] V) : e (f.baseChange K t) = g (e t) := by
    induction t using TensorProduct.inductionOn with
    | add t u ht hu => rw [map_add, map_add, ht, hu, map_add, map_add]
    | tmul a x =>
      rw [LinearMap.baseChange_tmul]
      simpa only [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        congrArg (fun z => a • z) (hf x)
  have hk : (f.ker).baseChange K = (f.baseChange K).ker :=
    (Module.Flat.ker_lTensor_eq K K f).symm
  rw [span_image_eq_map_baseChange, hk]
  ext y
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker, ← e.map_eq_zero_iff,
    h, e.apply_symm_apply]

/-- Once the extended summands lie in independent subspaces, exhaustion forces equality. -/
private theorem span_image_grading (U : ℤ → Submodule k V) (U' : ℤ → Submodule K W)
    (hU : DirectSum.IsInternal U) (hU' : iSupIndep U')
    (hmem : ∀ n, ∀ x ∈ U n, e (1 ⊗ₜ[k] x) ∈ U' n) (n : ℤ) :
    Submodule.span K ((fun x => e (1 ⊗ₜ[k] x)) '' (U n : Set V)) = U' n := by
  have hsum : (⨆ i, ((U i).baseChange K).map e.toLinearMap) = ⊤ := by
    have hb : DirectSum.IsInternal (fun i => (U i).baseChange K) :=
      DirectSum.IsInternal.baseChange U hU
    rw [← Submodule.map_iSup, hb.submodule_iSup_eq_top, Submodule.map_top, LinearEquiv.range]
  have heq : (fun i => ((U i).baseChange K).map e.toLinearMap) = U' := by
    apply (hU'.le_iff_eq_of_iSup_eq_top hsum).mp
    intro i
    change ((U i).baseChange K).map e.toLinearMap ≤ U' i
    rw [← span_image_eq_map_baseChange e]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact hmem i x hx
  rw [span_image_eq_map_baseChange]
  exact congrFun heq n

end Linear

set_option maxRecDepth 4096 in
/-- Flatness identifies the extended kernel of the principal adjoint action. -/
theorem principalCentralizer_baseChange :
    Submodule.span K (p.lieBaseChange K '' (principalCentralizer p : Set _)) =
      principalCentralizer q.pinning := by
  let := p.locallyOfFiniteType
  refine span_image_ker (Lie.schemeScalarExtension (K := K) G)
    (LieAlgebra.ad k _ (principalPlus p)) (LieAlgebra.ad K _ (principalPlus q.pinning)) ?_
  intro x
  change p.lieBaseChange K ⁅principalPlus p, x⁆ = ⁅principalPlus q.pinning, p.lieBaseChange K x⁆
  rw [lieBaseChange_lie, principalPlus_baseChange q]

set_option maxRecDepth 4096 in
private theorem weightSpace_baseChange (χ : characterLattice q.pinning.torus) :
    weightSpace q.pinning.inclusion χ =
      weightSpace (p.baseChangeInclusion K) (characterLattice.congr q.torusIso χ) := by
  let e : (p.baseChangeTorus K).toGrp ≅ q.pinning.torus.toGrp :=
    ⟨CommGroupScheme.groupHom q.torusIso.inv, CommGroupScheme.groupHom q.torusIso.hom,
      congrArg Additive.toMul q.torusIso.inv_hom_id,
      congrArg Additive.toMul q.torusIso.hom_inv_id⟩
  rw [← q.inclusion_eq]
  exact (weightSpace_comapIso (T := p.baseChangeTorus K) (T' := q.pinning.torus)
    e (p.baseChangeInclusion K) χ).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Every homogeneous vector stays in its degree, including the full toral space at zero. -/
theorem lieBaseChange_mem_principalGrade (n : ℤ) (x : Additive (lieKernel G k))
    (hx : x ∈ principalGrade p n) : p.lieBaseChange K x ∈ principalGrade q.pinning n := by
  let := p.locallyOfFiniteType
  by_cases hn : n = 0
  · subst n
    rw [principalGrade_zero_eq_weightSpace] at hx ⊢
    have he : characterLattice.congr q.torusIso 0 = 0 :=
      (characterLattice.congr q.torusIso).toAddMonoidHom.map_zero
    rw [weightSpace_baseChange q, he]
    have h := weightSpace_baseChange_mem (K := K) G p.inclusion 0 hx
    rw [map_zero] at h
    exact h
  rw [principalGrade, ite_eq_right hn, iSup_subtype'] at hx
  refine Submodule.iSup_induction _ hx (motive := fun y =>
    p.lieBaseChange K y ∈ principalGrade q.pinning n) ?_ ?_ ?_
  · rintro ⟨i, hi⟩ y hy
    obtain ⟨j, rfl⟩ := q.indexEquiv.surjective i
    rw [← hi, ← height_baseChange q]
    apply rootWeightSpace_le_principalGrade
    rw [weightSpace_baseChange q, q.root_eq]
    exact weightSpace_baseChange_mem (K := K) G p.inclusion _ hy
  · rw [lieBaseChange_zero]
    exact Submodule.zero_mem _
  · intro y z hy hz
    rw [lieBaseChange_add]
    exact Submodule.add_mem _ hy hz

set_option maxRecDepth 4096 in
/-- Each height space over the extension is spanned by the corresponding original one. -/
theorem principalGrade_baseChange (n : ℤ) :
    Submodule.span K (p.lieBaseChange K '' (principalGrade p n : Set _)) =
      principalGrade q.pinning n := by
  let := p.locallyOfFiniteType
  have h : DirectSum.IsInternal (principalGrade p) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_principalGrade p, iSup_principalGrade p⟩
  exact span_image_grading (Lie.schemeScalarExtension (K := K) G) (principalGrade p)
    (principalGrade q.pinning) h (iSupIndep_principalGrade q.pinning)
    (lieBaseChange_mem_principalGrade q) n

set_option maxRecDepth 4096 in
private theorem lieBaseChange_mem_derived (p : SplitPinning G) (K : Type u) [Field K]
    [Algebra k K] {x : Additive (lieKernel G k)} (hx : x ∈ (derivedSubgroup G).lie k) :
    p.lieBaseChange K x ∈
      (derivedSubgroup ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)).lie K := by
  let := p.locallyOfFiniteType
  rw [← derivedSubgroup_baseChange_eq_of_field, SubgroupFunctor.mem_lie_baseChange_iff,
    SplitPinning.lieBaseChange, Lie.schemeScalarExtension_tmul, one_smul,
    LinearEquiv.apply_symm_apply]
  exact (derivedSubgroup G).lie_map_mem k (Algebra.ofId k K) hx

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
/-- Scalar extension preserves the defining conditions of any triple, including
membership in the derived Lie algebra and the empty-root normalization. -/
theorem IsPrincipalTriple.baseChange {h f : Additive (lieKernel G k)}
    (hf : IsPrincipalTriple p h f) :
    IsPrincipalTriple q.pinning (p.lieBaseChange K h) (p.lieBaseChange K f) := by
  obtain ⟨ht, hd, he, hm, hp, h0⟩ := hf
  refine ⟨?_, lieBaseChange_mem_derived p K hd, ?_, ?_, ?_, ?_⟩
  · have ht' : h ∈ principalGrade p 0 := by rwa [principalGrade, ite_eq_left rfl]
    have hext := lieBaseChange_mem_principalGrade q 0 h ht'
    rwa [principalGrade, ite_eq_left rfl] at hext
  · rw [← principalPlus_baseChange q, ← lieBaseChange_lie, he, two_smul, two_smul,
      lieBaseChange_add]
  · rw [← lieBaseChange_lie, hm, neg_smul, neg_smul, two_smul, two_smul,
      lieBaseChange_neg, lieBaseChange_add]
  · rw [← principalPlus_baseChange q, ← lieBaseChange_lie, hp]
  · intro hempty
    rw [h0 ⟨fun i => hempty.false (q.indexEquiv.symm i)⟩, lieBaseChange_zero]

set_option maxRecDepth 4096 in
/-- Scalar extension of the pinned sum, grading, centralizer and distinguished triple. -/
theorem principalBaseChange : PrincipalBaseChangeStatement.{u} := by
  intro k K _ _ _ G _ p q
  refine ⟨goodCharacteristic_baseChange q, lieBaseChange_lie p K, principalPlus_baseChange q,
    principalCentralizer_baseChange q, principalGrade_baseChange q, ?_⟩
  intro hk
  have hf := ((principalTriple k G p hk).2 (principalH p) (principalMinus p)).mpr ⟨rfl, rfl⟩
  have hK := (goodCharacteristic_baseChange q).mp hk
  exact ((principalTriple K _ q.pinning hK).2 _ _).mp (hf.baseChange q)

end Langlands.Ngo
