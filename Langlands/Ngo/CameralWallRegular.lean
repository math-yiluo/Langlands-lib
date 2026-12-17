import Langlands.Ngo.LieRegularPrincipal
import Langlands.Ngo.LieRegularRank
import Langlands.Ngo.ChevalleyDominance
import Langlands.Ngo.KostantToral
import Langlands.Ngo.PrincipalRootBracketProof
import Langlands.Ngo.PrincipalHeightProof
import Langlands.Ngo.ToralRootPrimeProof

/-! # Regular elements above a single root hyperplane -/

noncomputable section
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie CategoryTheory.MonObj TensorProduct
universe u
namespace Langlands.Ngo.Cameral.Wall
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  {K : Type u} [Field K] [Algebra k K]

section
open SplitCharacterPoint
variable {T : CommGroupScheme (Spec (CommRingCat.of k))} {A : Type u} [CommRing A] [Algebra k A]

theorem tangent_fst (χ : characterLattice T) (z : Additive (lieKernel T.toGrp A)) :
    (value χ z.toMul.val : DualNumber A).fst = 1 := by
  have h := value_affineMap (TrivSqZeroExt.fstHom k A A) χ z.toMul.val
  change (value χ (Lie.reduction T.toGrp z.toMul.val) : A) = _ at h
  rw [show Lie.reduction T.toGrp z.toMul.val = 1 from z.toMul.property] at h
  refine h.symm.trans ?_
  rw [value, MonObj.one_comp, map_one, Units.val_one]

variable [IsAffineHom T.X.hom]

private def differential (χ : characterLattice T) : Additive (lieKernel T.toGrp A) →ₗ[A] A where
  toFun z := (value χ z.toMul.val : DualNumber A).snd
  map_add' x y := by
    have h : value χ (x.toMul.val * y.toMul.val) = value χ x.toMul.val * value χ y.toMul.val := by
      rw [value, value, value, MonObj.mul_comp, map_mul]
    change (value χ (x.toMul.val * y.toMul.val) : DualNumber A).snd = _
    rw [h, Units.val_mul, TrivSqZeroExt.snd_mul, tangent_fst, tangent_fst]
    rw [one_smul, MulOpposite.op_one, one_smul, add_comm]
  map_smul' c x := by
    rw [lieKernel_smul_toMul, lieKernelScale_val, value_affineMap]
    exact GeneralLinear.DualNumber.epsilonScale_snd c (value χ x.toMul.val)

private lemma differential_extend (χ : characterLattice T) (x : Additive (lieKernel T.toGrp k)) :
    differential χ (Kostant.extend A x) = algebraMap k A (differential χ x) := by
  unfold Kostant.extend differential
  simp only [LinearMap.coe_mk, AddHom.coe_mk, lieKernelMapLinear_toMul,
    lieKernelMap_val, value_affineMap]
  rfl
end

local notation "L" => Additive (lieKernel G k)
local notation "W" => weightSpace p.inclusion
local notation "T" => p.torus.toGrp
local notation "Λ" => characterLattice p.torus

variable [IsAffineHom p.torus.X.hom]

private theorem bracket_base {β : Λ} {v : L} (hv : v ∈ W β) (y : Additive (lieKernel T k)) :
    ⁅Lie.targetMapLinear p.inclusion k y, v⁆ = differential β y • v := by
  let := p.isConnectedReductive.smooth
  let c := Lie.finiteCoordinates G
  apply (c.equiv (.of _ k)).injective
  rw [← Lie.adjointDifferentialLieHom_apply_bracket c, map_smul]
  exact Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace c p.inclusion hv y.toMul

private theorem bracket_extend {β : Λ} {v : L} (hv : v ∈ W β) (y : Additive (lieKernel T K)) :
    ⁅Lie.targetMapLinear p.inclusion K y, Kostant.extend K v⁆ =
      differential β y • Kostant.extend K v := by
  let := p.isSplitTorus.isAffineHom
  let := p.isSplitTorus.smooth
  obtain ⟨t, rfl⟩ := (Lie.kernelScalarExtension T K).surjective y
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, add_lie, ha, hb, map_add, add_smul]
  | tmul c y =>
    rw [Lie.kernelScalarExtension_tmul, map_smul, map_smul, smul_lie, smul_assoc]
    congr 1
    rw [differential_extend]
    have he : Lie.targetMapLinear p.inclusion K (Kostant.extend K y) =
        Kostant.extend K (Lie.targetMapLinear p.inclusion k y) :=
      congrArg Additive.ofMul (lieKernelMap_target p.inclusion (Algebra.ofId k K) y.toMul).symm
    rw [he, show ⁅Kostant.extend K (Lie.targetMapLinear p.inclusion k y), Kostant.extend K v⁆ =
      Kostant.extend K ⁅Lie.targetMapLinear p.inclusion k y, v⁆ from
        (Lie.lieKernelMapLinear_lie _ _ _).symm, bracket_base p hv]
    exact map_smulₛₗ _ _ _

open Module

private theorem ker_bound {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (d : M →ₗ[K] M) (V : Submodule K M) (F H : M) (hH : H ≠ 0)
    (hd : d F = H) (hV : H ∈ V) (htop : d.range ⊔ V ⊔ K ∙ F = ⊤) :
    finrank K d.ker ≤ finrank K V := by
  have hF : F ≠ 0 := fun e => hH (hd.symm.trans (by rw [e, map_zero]))
  have hp : 0 < finrank K (d.range ⊓ V : Submodule K M) :=
    finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨H, ⟨⟨F, hd⟩, hV⟩⟩, fun h => hH (congrArg Subtype.val h)⟩
  have h₁ := d.range.finrank_sup_add_finrank_inf_eq V
  have h₂ := (d.range ⊔ V).finrank_sup_add_finrank_inf_eq (K ∙ F)
  rw [htop, finrank_top, finrank_span_singleton hF] at h₂
  have h₃ := d.finrank_range_add_finrank_ker
  omega

omit [IsAffineHom p.torus.X.hom] in
private theorem line_mem (U : Submodule K (Additive (lieKernel G K)))
    {β : Λ} {e v : L} (hβ : finrank k (W β) = 1) (he : e ∈ W β)
    (hne : e ≠ 0) (hu : Kostant.extend K e ∈ U) (hv : v ∈ W β) :
    Kostant.extend K v ∈ U := by
  have h := (finrank_eq_one_iff_of_nonzero (K := k) (⟨e, he⟩ : W β)
    (fun h => hne (congrArg Subtype.val h))).mp hβ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (show (⟨v, hv⟩ : W β) ∈ k ∙ (⟨e, he⟩ : W β) by rw [h]; exact Submodule.mem_top)
  rw [← show c • e = v from congrArg Subtype.val hc]
  unfold Kostant.extend
  rw [map_smulₛₗ]
  exact U.smul_mem _ hu

private lemma extend_target (z : Additive (lieKernel T k)) :
    Kostant.extend K (Lie.targetMapLinear p.inclusion k z) =
    Lie.targetMapLinear p.inclusion K (Kostant.extend K z) :=
  congrArg Additive.ofMul (lieKernelMap_target p.inclusion (Algebra.ofId k K) z.toMul)

private theorem zero_mem (U : Submodule K (Additive (lieKernel G K)))
    (hT : LinearMap.range (Lie.targetMapLinear p.inclusion K) ≤ U)
    {v : L} (hv : v ∈ W 0) : Kostant.extend K v ∈ U := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  let : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  obtain ⟨z, hz⟩ := Lie.zeroWeightMap_surjective_of_selfCentralizing p.inclusion
    (maximalTorusCentralizer k G p.isConnectedReductive p.torus p.inclusion p.isMaximalTorus)
    ⟨v, hv⟩
  rw [← show Lie.targetMapLinear p.inclusion k z = v from congrArg Subtype.val hz,
    extend_target]
  exact hT ⟨_, rfl⟩

private lemma bracket_toral {ξ : lieKernel T K} {x : toralAlgebra k Λ →ₐ[k] K}
    (hx : IsToralTangent ξ x) {β : Λ} {v : L} (hv : v ∈ W β) :
    ⁅toralVector p ξ, Kostant.extend K v⁆ =
      x (toralLinear k β) • Kostant.extend K v := by
  rw [hx]
  exact bracket_extend p hv (Additive.ofMul ξ)

private lemma root_step {ξ : lieKernel T K} {x : toralAlgebra k Λ →ₐ[k] K}
    (hx : IsToralTangent ξ x) (E : L) (U : Submodule K (Additive (lieKernel G K)))
    (had : LinearMap.range (LieAlgebra.ad K _ (toralVector p ξ + Kostant.extend K E)) ≤ U)
    {β : Λ} (hn : x (toralLinear k β) ≠ 0) {v : L} (hv : v ∈ W β)
    (hh : Kostant.extend K ⁅E,v⁆ ∈ U) : Kostant.extend K v ∈ U := by
  have he : ⁅toralVector p ξ + Kostant.extend K E, Kostant.extend K v⁆ ∈ U :=
    had ⟨_, rfl⟩
  rw [add_lie, bracket_toral p hx hv, show ⁅Kostant.extend K E, Kostant.extend K v⁆ =
      Kostant.extend K ⁅E,v⁆ from (Lie.lieKernelMapLinear_lie _ _ _).symm] at he
  have h := U.smul_mem (x (toralLinear k β))⁻¹ (U.sub_mem he hh)
  rwa [add_sub_cancel_right, inv_smul_smul₀ hn] at h

private theorem span_top (i : p.rootIndex) {ξ : lieKernel T K}
    {x : toralAlgebra k Λ →ₐ[k] K} (hx : IsToralTangent ξ x)
    (hn : ∀ j, p.rootDatum.root j ≠ p.rootDatum.root i →
      p.rootDatum.root j ≠ -p.rootDatum.root i → x (toralLinear k (p.rootDatum.root j)) ≠ 0)
    {E F : L} (he : E ∈ W (p.rootDatum.root i)) (hf : F ∈ W (-p.rootDatum.root i))
    (he0 : E ≠ 0) (hf0 : F ≠ 0)
    (U : Submodule K (Additive (lieKernel G K)))
    (hT : LinearMap.range (Lie.targetMapLinear p.inclusion K) ≤ U)
    (had : LinearMap.range (LieAlgebra.ad K _ (toralVector p ξ + Kostant.extend K E)) ≤ U)
    (hE : Kostant.extend K E ∈ U) (hF : Kostant.extend K F ∈ U) : U = ⊤ := by
  classical
  let := p.isConnectedReductive.smooth
  let := Fintype.ofFinite p.rootIndex
  let bad (β : Λ) := ∃ v ∈ W β, Kostant.extend K v ∉ U
  have root (β : Λ) (h : bad β) : ∃ j, p.rootDatum.root j = β := by
    obtain ⟨v, hv, hnot⟩ := h
    have hβ : β ≠ 0 := by
      rintro rfl
      exact hnot (zero_mem p U hT hv)
    have hne : W β ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at hv
      apply hnot
      rw [hv]
      unfold Kostant.extend
      rw [map_zero]
      exact U.zero_mem
    change β ∈ Set.range p.rootDatum.root
    rw [p.isRootDatum.2.1]
    exact ⟨hβ, hne⟩
  have hall (β : Λ) (v : L) (hv : v ∈ W β) : Kostant.extend K v ∈ U := by
    by_contra hnot
    obtain ⟨j, hj⟩ := root β ⟨v, hv, hnot⟩
    let S := Finset.univ.filter fun j => bad (p.rootDatum.root j)
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm ▸ ⟨v, hv, hnot⟩⟩
    let d := p.rootDatum.toLinearMap.flip (p.rootDatum.coroot i)
    obtain ⟨m, hm, hmax⟩ := S.exists_max_image (fun j => d (p.rootDatum.root j)) ⟨j, hjS⟩
    obtain ⟨w, hw, hw'⟩ := (Finset.mem_filter.mp hm).2
    apply hw'
    by_cases hp : p.rootDatum.root m = p.rootDatum.root i
    · rw [hp] at hw
      exact line_mem p U (finrank_pinnedRootWeightSpace p i) he he0 hE hw
    by_cases hm' : p.rootDatum.root m = -p.rootDatum.root i
    · rw [hm'] at hw
      have hdim := finrank_pinnedRootWeightSpace p m
      rw [hm'] at hdim
      exact line_mem p U hdim hf hf0 hF hw
    apply root_step p hx E U had (hn m hp hm') hw
    by_contra hh
    have hb : bad (p.rootDatum.root i + p.rootDatum.root m) :=
      ⟨_, Lie.lie_mem_weightSpace_add p.inclusion he hw, hh⟩
    obtain ⟨n, hn⟩ := root _ hb
    have hle := hmax n (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn.symm ▸ hb⟩)
    have hd : d (p.rootDatum.root i) = 2 := by
      rw [show d (p.rootDatum.root i) = p.rootDatum.pairing i i from
        p.rootDatum.coroot_root_eq_pairing i i, p.rootDatum.pairing_same]
    rw [hn, map_add, hd] at hle
    omega
  apply top_unique
  intro v hv
  clear hv
  obtain ⟨z, rfl⟩ := (Lie.kernelScalarExtension G K).surjective v
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add]; exact U.add_mem ha hb
  | tmul c z =>
    rw [Lie.kernelScalarExtension_tmul]
    apply U.smul_mem
    have hz : z ∈ iSup W := by
      rw [(isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus
        p.inclusion).submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun y =>
      lieKernelMapLinear G (Algebra.ofId k K) y ∈ U) hz hall ?_ ?_
    · rw [map_zero]; exact U.zero_mem
    · intro a b ha hb; rw [map_add]; exact U.add_mem ha hb

private lemma pair_self (i : p.rootIndex) :
    differential (p.rootDatum.root i)
      (Additive.ofMul (Lie.cocharacterTangent (p.rootDatum.coroot i))) = (2 : k) := by
  change (Lie.characterValue (p.rootDatum.root i)
    (Lie.cocharacterTangent (p.rootDatum.coroot i)).val : DualNumber k).snd = _
  rw [Lie.characterValue_cocharacterTangent_snd, ← p.isRootDatum.1]
  change (p.rootDatum.pairing i i : k) = _
  rw [p.rootDatum.pairing_same, Int.cast_ofNat]

private lemma coroot_ne (hc : GoodCharacteristic k p.base) (i : p.rootIndex) :
    Kostant.extend K (Lie.targetMapLinear p.inclusion k
      (Additive.ofMul (Lie.cocharacterTangent (p.rootDatum.coroot i)))) ≠ 0 := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  let : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  rw [extend_target]
  intro he
  have h := Lie.targetMapLinear_injective p.inclusion K (he.trans (map_zero _).symm)
  have hd := congrArg (differential (p.rootDatum.root i)) h
  rw [differential_extend, pair_self, map_zero] at hd
  exact hc.two_ne_zero i ((algebraMap k K).injective (hd.trans (map_zero _).symm))

private theorem wall_bound (hc : GoodCharacteristic k p.base) (i : p.rootIndex)
    {E F : L} (he : E ∈ W (p.rootDatum.root i)) (hf : F ∈ W (-p.rootDatum.root i))
    (hbr : ⁅E,F⁆ = Lie.targetMapLinear p.inclusion k
      (Additive.ofMul (Lie.cocharacterTangent (p.rootDatum.coroot i))))
    {ξ : lieKernel T K} {x : toralAlgebra k Λ →ₐ[k] K} (hx : IsToralTangent ξ x)
    (hx0 : x (toralLinear k (p.rootDatum.root i)) = 0)
    (hn : ∀ j, p.rootDatum.root j ≠ p.rootDatum.root i →
      p.rootDatum.root j ≠ -p.rootDatum.root i → x (toralLinear k (p.rootDatum.root j)) ≠ 0) :
    finrank K (LinearMap.ker (LieAlgebra.ad K _ (toralVector p ξ + Kostant.extend K E))) ≤
      finrank ℤ Λ := by
  let := p.isConnectedReductive.smooth
  let := p.isSplitTorus.smooth
  let : FiniteDimensional K (Additive (lieKernel G K)) :=
    Module.Finite.equiv ((Lie.finiteCoordinates G).equiv (.of k K)).symm
  let : FiniteDimensional K (Additive (lieKernel T K)) :=
    Module.Finite.equiv ((Lie.finiteCoordinates T).equiv (.of k K)).symm
  let d := LieAlgebra.ad K _ (toralVector p ξ + Kostant.extend K E)
  let V := LinearMap.range (Lie.targetMapLinear p.inclusion K)
  let z := Additive.ofMul (Lie.cocharacterTangent (p.rootDatum.coroot i))
  let H := Lie.targetMapLinear p.inclusion k z
  have hH : Kostant.extend K H ≠ 0 := coroot_ne p hc i
  have hne : ⁅E,F⁆ ≠ 0 := by
    intro h
    apply hH
    change Kostant.extend K (Lie.targetMapLinear p.inclusion k z) = 0
    rw [← show ⁅E,F⁆ = Lie.targetMapLinear p.inclusion k z from hbr, h]
    exact map_zero _
  have he0 : E ≠ 0 := fun h => hne (by rw [h, zero_lie])
  have hf0 : F ≠ 0 := fun h => hne (by rw [h, lie_zero])
  have hF : d (Kostant.extend K F) = Kostant.extend K H := by
    change ⁅toralVector p ξ + Kostant.extend K E, Kostant.extend K F⁆ = _
    have hneg : toralLinear k (-p.rootDatum.root i) = -toralLinear k (p.rootDatum.root i) := by
      rw [toralLinear, toralLinear, TensorProduct.tmul_neg, map_neg]
    rw [add_lie, bracket_toral p hx hf, hneg, map_neg, hx0, neg_zero, zero_smul, zero_add,
      show ⁅Kostant.extend K E, Kostant.extend K F⁆ = Kostant.extend K ⁅E,F⁆ from
        (Lie.lieKernelMapLinear_lie _ _ _).symm, hbr]
  have hV : Kostant.extend K H ∈ V := ⟨Kostant.extend K z, (extend_target p z).symm⟩
  have hE : Kostant.extend K E ∈ d.range := by
    have hw : H ∈ W 0 := (Lie.zeroWeightMap p.inclusion z).property
    have hz : x (toralLinear k 0) = 0 := by simp [toralLinear]
    have hd : d (Kostant.extend K H) =
        -(algebraMap k K 2) • Kostant.extend K E := by
      change ⁅toralVector p ξ + Kostant.extend K E, Kostant.extend K H⁆ = _
      rw [add_lie, bracket_toral p hx hw, hz, zero_smul, zero_add,
        ← lie_skew, show Kostant.extend K H = Lie.targetMapLinear p.inclusion K
          (Kostant.extend K z) from extend_target p z, bracket_extend p he,
        differential_extend, show differential (p.rootDatum.root i) z = 2 from pair_self p i,
        neg_smul]
    have h2 := neg_ne_zero.mpr ((map_ne_zero (algebraMap k K)).mpr (hc.two_ne_zero i))
    refine ⟨(-(algebraMap k K 2))⁻¹ • Kostant.extend K H, ?_⟩
    rw [map_smul, hd, inv_smul_smul₀ h2]
  refine (ker_bound d V _ _ hH hF hV ?_).trans ?_
  · refine span_top p i hx hn he hf he0 hf0 _ (le_sup_right.trans le_sup_left)
      (le_sup_left.trans le_sup_left) ?_ ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left hE)
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · apply (LinearMap.finrank_range_le (Lie.targetMapLinear p.inclusion K)).trans
    rw [p.isSplitTorus.finrank_characterLattice_eq_lieDimension, Lie.dimension,
      ← (Lie.kernelScalarExtension T K).finrank_eq, Module.finrank_baseChange]

open LocalSplitCell
private local instance : IsAffineHom (Ga k).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

omit [IsAffineHom p.torus.X.hom] in
/-- A parametrization of the root subgroup whose tangent translates the toral
element into the regular locus wherever only the given pair of roots vanishes. -/
theorem exists_regular (hc : GoodCharacteristic k p.base)
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    (i : p.rootIndex) :
    ∃ xp : Ga k ⟶ G, VectorGroup.IsTorusEquivariant p.inclusion xp (p.rootDatum.root i) ∧
      Lie.targetMapLinear xp k (gaEpsilon k) ≠ 0 ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (ξ : lieKernel T K)
        (x : toralAlgebra k Λ →ₐ[k] K), IsToralTangent ξ x →
        x (toralLinear k (p.rootDatum.root i)) = 0 →
        (∀ j, p.rootDatum.root j ≠ p.rootDatum.root i →
          p.rootDatum.root j ≠ -p.rootDatum.root i → x (toralLinear k (p.rootDatum.root j)) ≠ 0) →
        ∀ t : Spec (CommRingCat.of K),
          (Lie.vectorPoints G K (toralVector p ξ +
            Kostant.extend K (Lie.targetMapLinear xp k (gaEpsilon k)))).left t ∈ lieRegular p b := by
  let := p.isConnectedReductive.smooth
  let := p.isSplitTorus.isAffineHom
  obtain ⟨xp, xm, hp, hm, hrel⟩ := p.hasRootRankOneRelations i
  have hbr : ⁅Lie.targetMapLinear xp k (gaEpsilon k), Lie.targetMapLinear xm k (gaEpsilon k)⁆ =
      Lie.targetMapLinear p.inclusion k
        (Additive.ofMul (Lie.cocharacterTangent (p.rootDatum.coroot i))) := by
    rw [LinkedRoots.bracket_eq hrel]
    apply Additive.toMul.injective
    apply Subtype.ext
    exact (Category.assoc _ _ _).symm
  refine ⟨xp, hp, ?_, ?_⟩
  · intro hz
    apply coroot_ne (K := k) p hc i
    rw [← hbr, hz, zero_lie]
    exact map_zero _
  · intro K _ _ ξ x hx hx0 hn t
    exact mem_lieRegular_of_ker_ad p b hb
      (rank_le_stabilizerDimension_of_dominance p b hb (Chevalley.dominance p hc)) _
      (wall_bound p hc i (LinkedRoots.tangent_mem hp) (LinkedRoots.tangent_mem hm)
        hbr hx hx0 hn) t

end Langlands.Ngo.Cameral.Wall
