import Langlands.GroupScheme.Lie.TypeE8StandardA7
import Langlands.GroupScheme.Lie.SpecialLinearRootColumn
import Langlands.GroupScheme.Lie.SplitRootVector
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.HomScheme.KernelCorrection

/-! # Matrix root subspaces for the quintic calculation in split `E₈` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Matrix Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

open SpecialLinear.FinSucc

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

local notation "S" => SpecialLinear.groupScheme (Fin 8) (CommRingCat.of k)
local notation "M" => Additive (lieKernel S k)
local notation "V" => Additive (lieKernel G k)

/-- An actual automorphism of the ambient group sends split root-line vectors to
split root-line vectors. -/
theorem Lie.InSplitRootLine.targetMapLinear_iso {x : V} (hx : Lie.InSplitRootLine x)
    (F : G ≅ G) : Lie.InSplitRootLine (Lie.targetMapLinear F.hom k x) := by
  obtain ⟨T, t, hT, ht, α, hα, hx⟩ := hx
  have hsq : t ≫ F.hom = CommGroupScheme.groupHom (Iso.refl T).hom ≫ (t ≫ F.hom) := by
    change _ = 𝟙 T.toGrp ≫ t ≫ F.hom
    rw [Category.id_comp]
  exact ⟨T, t ≫ F.hom, hT, ht.comp_iso F, characterLattice.congr (Iso.refl T) α,
    (roots_mem_of_transport_iff (Iso.refl T) F hsq α).mpr hα,
    lieKernelHomLinear_mem_weightSpace_of_transport (Iso.refl T) F.hom hsq α hx⟩

namespace TypeE8StandardA7

variable {p : SplitPinning G} {e : p.base.support ≃ Fin 8}

private def lieMap (A : TypeE8StandardA7 p e) : M →ₗ[k] V := Lie.targetMapLinear A.hom k

private theorem lieMap_injective (A : TypeE8StandardA7 p e) : Function.Injective A.lieMap := by
  let : Mono A.hom.hom.hom := A.closed.mono_overHom
  exact Lie.targetMapLinear_injective A.hom k

private def entry (i j : Fin 8) (h : i ≠ j) : M :=
  Classical.choose (exists_lieMatrix_eq (R := CommRingCat.of k) (Matrix.single i j 1)
    (Matrix.trace_single_eq_of_ne i j 1 h))

private theorem lieMatrix_entry (i j : Fin 8) (h : i ≠ j) :
    lieMatrix (entry (k := k) i j h) = Matrix.single i j 1 :=
  Classical.choose_spec (exists_lieMatrix_eq (R := CommRingCat.of k) (Matrix.single i j 1)
    (Matrix.trace_single_eq_of_ne i j 1 h))

private def lieColumn (j : Fin 8) (n : ℕ) (f : Fin n → Fin 8) (hf : ∀ i, f i ≠ j) :
    (Fin n → k) →ₗ[k] M := ∑ i, (LinearMap.proj i).smulRight (entry (f i) j (hf i))

private theorem lieColumn_apply (j : Fin 8) (n : ℕ) (f : Fin n → Fin 8) (hf : ∀ i, f i ≠ j)
    (v : Fin n → k) : lieColumn j n f hf v = ∑ i, v i • entry (f i) j (hf i) := by
  simp [lieColumn, LinearMap.sum_apply]

private theorem columnEntry_eq (j : Fin 8) (n : ℕ) (f : Fin n → Fin 8) (hf : ∀ i, f i ≠ j)
    (v : Fin n → k) (i : Fin 8) (l : Fin 8) :
    lieMatrix (lieColumn j n f hf v) i l = ∑ a, if f a = i ∧ j = l then v a else 0 := by
  simp only [lieColumn_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    lieMatrix_entry, Matrix.single_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp_all

private theorem lieColumn_injective (j : Fin 8) (n : ℕ) (f : Fin n → Fin 8)
    (hf : ∀ i, f i ≠ j) (hf' : Function.Injective f) : Function.Injective (lieColumn (k := k) j n f hf) := by
  intro v w h
  funext i
  have hh := congrArg (fun x : M => lieMatrix x (f i) j) h
  simpa only [columnEntry_eq, and_true, hf'.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    using hh

private def columnSubmodule (j : Fin 8) : Submodule k M where
  carrier := {x | ∀ i l, l ≠ j → lieMatrix x i l = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i l h
    simp only [map_add, Matrix.add_apply, hx i l h, hy i l h, add_zero]
  smul_mem' := by
    intro c x hx i l h
    simp only [map_smul, Matrix.smul_apply, hx i l h, smul_zero]

private theorem lieColumn_mem (j : Fin 8) (n : ℕ) (f : Fin n → Fin 8) (hf : ∀ i, f i ≠ j)
    (v : Fin n → k) : lieColumn j n f hf v ∈ columnSubmodule j := by
  intro i l hl
  simp [columnEntry_eq, Ne.symm hl]

private theorem entry_mem_column (i j : Fin 8) (h : i ≠ j) :
    entry (k := k) i j h ∈ columnSubmodule j := by
  intro a b hb
  rw [lieMatrix_entry]
  exact Matrix.single_apply_of_ne _ _ _ _ _ (fun he => hb he.2.symm)

private theorem inSplitRootLine_of_mem_column (A : TypeE8StandardA7 p e) (j : Fin 8)
    {x : M} (hx : x ∈ columnSubmodule j) : Lie.InSplitRootLine (A.lieMap x) := by
  let v : Fin 8 → k := fun i => lieMatrix x i j
  have hvj : v j = 0 := by
    have ht := trace_lieMatrix x
    change ∑ i, lieMatrix x i i = 0 at ht
    rwa [Finset.sum_eq_single j (fun i _ hi => hx i i hi) (by simp)] at ht
  have he : lieMatrix x = Matrix.vecMulVec v (Pi.single j 1) := by
    ext i l
    by_cases h : j = l
    · subst l
      simp [Matrix.vecMulVec_apply, v]
    · rw [hx i l (Ne.symm h)]
      simp [Matrix.vecMulVec_apply, h]
  by_cases hv : v = 0
  · have hx0 : x = 0 := lieMatrix_injective (by rw [he, hv, Matrix.zero_vecMulVec, map_zero])
    rw [hx0, map_zero]
    exact p.inSplitRootLine (e.symm 0).val ((weightSpace _ _).zero_mem)
  · obtain ⟨i, g, y, hij, hweight, hy⟩ := exists_adjoint_rootVector_of_lieMatrix_column j v hvj hv he
    have hroot := p.inSplitRootLine (A.rootIndex i j hij) (A.weight i j hij y hweight)
    let g' := HomScheme.basePointOfAffine G (g ≫ A.hom.hom.hom)
    have hconst : G.constantPoint g' ((algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of (CommRingCat.of k) k))) = g ≫ A.hom.hom.hom := by
      dsimp only [g']
      rw [HomScheme.constantPoint_basePointOfAffine,
        show Algebra.ofId (CommRingCat.of k) k = AlgHom.id _ _ from Subsingleton.elim _ _,
        Lie.affineMap_id]
    have h := hroot.targetMapLinear_iso (G.innerIso g')
    rwa [Lie.targetMapLinear_innerIso, hconst, adjoint_comp_targetMapLinear, hy] at h

/-- A single-column matrix subspace in the standard `A₇` has dimension at
least seven and consists of split root-line vectors in the ambient group. -/
theorem exists_rootLineSubspace (A : TypeE8StandardA7 p e) :
    ∃ U : Submodule k V, 7 ≤ Module.finrank k U ∧ ∀ x ∈ U, Lie.InSplitRootLine x := by
  let j : Fin 8 := 6
  let f := j.succAbove
  have hf (i : Fin 7) : f i ≠ j := Fin.succAbove_ne _ _
  let l := A.lieMap.comp (lieColumn j 7 f hf)
  have hl : Function.Injective l :=
    A.lieMap_injective.comp (lieColumn_injective j 7 f hf Fin.succAbove_right_injective)
  have hd : Module.finrank k l.range = 7 := by
    rw [LinearMap.finrank_range_of_inj hl, Module.finrank_pi, Fintype.card_fin]
  refine ⟨l.range, hd.ge, ?_⟩
  rintro _ ⟨v, hv⟩
  rw [← hv]
  exact A.inSplitRootLine_of_mem_column j (lieColumn_mem j 7 f hf v)

private def sixRows (i : Fin 6) : Fin 8 := i.castLE (by decide)

private theorem sixRows_ne_six (i : Fin 6) : sixRows i ≠ 6 := by
  intro h
  have he := congrArg Fin.val h
  change i.val = 6 at he
  omega

private theorem sixRows_ne_seven (i : Fin 6) : sixRows i ≠ 7 := by
  intro h
  have he := congrArg Fin.val h
  change i.val = 7 at he
  omega

private theorem corootChar_sixRows (i : Fin 6) :
    corootChar 7 k (sixRows i) 6 =
      ∑ r : Fin 7, (if i.val ≤ r.val ∧ r.val < 6 then 1 else 0 : ℤ) •
        corootChar 7 k r.castSucc r.succ := by
  let m := GeneralLinear.cocharacterCoordEquiv (Fin 7) k
  apply m.injective
  change m.toLinearMap _ = m.toLinearMap _
  simp only [map_sum, map_smul]
  simp only [m, LinearEquiv.coe_coe, corootChar, cocharacterCoordEquiv_cochar]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hc : ∀ (i : Fin 6) (j : Fin 7), delta (sixRows i) 6 j.castSucc =
      ∑ r : Fin 7, (if i.val ≤ r.val ∧ r.val < 6 then 1 else 0 : ℤ) *
        delta r.castSucc r.succ j.castSucc := by decide
  exact hc i j

private theorem corootChar_swap (i j : Fin 8) : corootChar 7 k j i = -corootChar 7 k i j := by
  let m := GeneralLinear.cocharacterCoordEquiv (Fin 7) k
  apply m.injective
  change m.toLinearMap _ = m.toLinearMap _
  simp only [map_neg]
  simp only [m, LinearEquiv.coe_coe, corootChar, cocharacterCoordEquiv_cochar]
  funext c
  simp [delta, neg_sub]

private theorem endpointLine (A : TypeE8StandardA7 p e) :
    (p.rootDatum.root (A.rootIndex 7 6 (by decide))) =
      -p.rootDatum.root (e.symm 7).val := by
  let a := (e.symm 7).val
  let P := p.rootDatum
  have he : A.rootIndex 7 6 (by decide) = P.reflectionPerm a a := by
    apply P.coroot.injective
    rw [P.coroot_reflectionPerm, P.coreflection_apply_self, ← A.coroot_eq, corootChar_swap 6 7,
      map_neg]
    exact congrArg Neg.neg (A.simpleCoroot_eq (6 : Fin 7))
  rw [he, P.root_reflectionPerm, P.reflection_apply_self]

variable [CharZero k] [LocallyOfFiniteType G.X.hom]

private theorem lies_and_pairs_zero_of_pairing_zero (p : SplitPinning G)
    (hsym : ∀ a b, p.rootDatum.pairing a b = p.rootDatum.pairing b a)
    {a b : p.rootIndex} (hab : p.rootDatum.pairing a b = 0)
    {x y : V} (hx : x ∈ weightSpace p.inclusion (p.rootDatum.root a))
    (hy : y ∈ weightSpace p.inclusion (p.rootDatum.root b)) :
    ⁅x, y⁆ = 0 ∧ killingForm k V x y = 0 := by
  let P := p.rootDatum
  let : P.IsReduced := p.isReduced
  let : Module.IsTorsionFree ℤ (characterLattice p.torus) :=
    (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective.moduleIsTorsionFree
      _ (fun r x => map_smul P.toLinearMap r x)
  have hba : P.pairing b a = 0 := (hsym b a).trans hab
  have hval : P.toLinearMap (P.root a + P.root b) (P.coroot a) = 2 := by
    simp only [map_add, LinearMap.add_apply, RootPairing.root_coroot_eq_pairing,
      RootPairing.pairing_same, hba, add_zero]
  have hn : P.root a + P.root b ≠ 0 := by
    intro h
    rw [h, map_zero, LinearMap.zero_apply] at hval
    norm_num at hval
  refine ⟨?_, Lie.killingForm_eq_zero_of_weight_sum_ne_zero p.inclusion p.isSplitTorus hx hy hn⟩
  by_contra hne
  have hbr := Lie.lie_mem_weightSpace_add p.inclusion hx hy
  have hroot : P.root a + P.root b ∈ roots p.inclusion :=
    ⟨hn, fun he => hne ((Submodule.mem_bot k).mp (he ▸ hbr))⟩
  obtain ⟨c, hc⟩ := p.isRootDatum.2.1.symm ▸ hroot
  have hca : P.pairing c a = 2 := by
    rw [← RootPairing.root_coroot_eq_pairing, hc, hval]
  have he := (P.pairing_two_two_iff c a).mp ⟨hca, (hsym a c).trans hca⟩
  apply P.ne_zero b
  rw [he, left_eq_add] at hc
  exact hc

/-- The first six entries of column six give the root subspace used for the
second quintic equation. The endpoint vector in row seven belongs to the
full root column, brackets trivially with the six entries, and generates
them under its adjoint action on column seven. -/
theorem exists_quinticRootSubspaces (A : TypeE8StandardA7 p e)
    (hsym : ∀ a b, p.rootDatum.pairing a b = p.rootDatum.pairing b a)
    (θ : p.rootIndex) (hθ : ∀ i : Fin 8, p.rootDatum.pairing θ (e.symm i).val =
      if i = 7 then 1 else 0) (z y : V)
    (hz : z ∈ weightSpace p.inclusion (p.rootDatum.root θ))
    (hy : y ∈ weightSpace p.inclusion (-p.rootDatum.root (e.symm 7).val)) (hy0 : y ≠ 0) :
    ∃ (U W : Submodule k V), Module.finrank k W = 6 ∧ W ≤ U ∧ y ∈ U ∧
      (∀ x ∈ U, Lie.InSplitRootLine x) ∧ ∀ x ∈ W,
        killingForm k V z x = 0 ∧ ⁅z, x⁆ = 0 ∧ ⁅y, x⁆ = 0 ∧ ∃ t : V, ⁅y, t⁆ = x := by
  classical
  let C := columnSubmodule (k := k) 6
  let f := A.lieMap.comp (lieColumn (k := k) 6 6 sixRows sixRows_ne_six)
  let P := p.rootDatum
  let X := entry (k := k) 7 6 (by decide)
  let u := A.lieMap X
  have hu : u ∈ weightSpace p.inclusion (-P.root (e.symm 7).val) := by
    rw [← A.endpointLine]
    exact A.weight 7 6 (by decide) X (mem_weightSpace_of_lieMatrix_single (lieMatrix_entry _ _ _))
  have hu0 : u ≠ 0 := by
    intro h
    have hX := A.lieMap_injective (h.trans (map_zero A.lieMap).symm)
    have hh := congrArg (fun v : M => lieMatrix v (7 : Fin 8) 6) hX
    simp [X, lieMatrix_entry] at hh
  have hdim : Module.finrank k (weightSpace p.inclusion (-P.root (e.symm 7).val)) = 1 := by
    rw [← A.endpointLine]
    have ha : P.root (A.rootIndex 7 6 (by decide)) ∈ roots p.inclusion :=
      p.isRootDatum.2.1 ▸ Set.mem_range_self _
    obtain ⟨E⟩ := splitRootLieLine k G p.isConnectedReductive p.torus p.isSplitTorus p.inclusion
      p.isMaximalTorus _ ha
    simpa only [Module.finrank_self] using E.finrank_eq.symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (eq_span_singleton_of_mem_of_finrank_eq_one hdim hu hu0 ▸ hy)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hy0 (by simpa only [zero_smul] using hc.symm)
  have hf : Function.Injective f :=
    A.lieMap_injective.comp
      (lieColumn_injective 6 6 sixRows sixRows_ne_six (Fin.castLE_injective (by decide)))
  have hd : Module.finrank k f.range = 6 := by
    rw [LinearMap.finrank_range_of_inj hf, Module.finrank_pi, Fintype.card_fin]
  have hWU : f.range ≤ C.map A.lieMap := by
    rintro _ ⟨v, rfl⟩
    exact ⟨_, lieColumn_mem 6 6 sixRows sixRows_ne_six v, rfl⟩
  have hyU : y ∈ C.map A.lieMap := by
    rw [← hc]
    exact Submodule.smul_mem _ _ ⟨X, entry_mem_column _ _ _, rfl⟩
  refine ⟨C.map A.lieMap, f.range, hd, hWU, hyU, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact A.inSplitRootLine_of_mem_column 6 hx
  · rintro _ ⟨v, rfl⟩
    let t (i : Fin 6) := entry (k := k) (sixRows i) 6 (sixRows_ne_six i)
    let t' (i : Fin 6) := entry (k := k) (sixRows i) 7 (sixRows_ne_seven i)
    have hv : f v = ∑ i, v i • A.lieMap (t i) := by
      change A.lieMap (lieColumn 6 6 sixRows sixRows_ne_six v) = _
      simp only [lieColumn_apply, map_sum, map_smul, t]
    rw [hv]
    have hab (i : Fin 6) : P.pairing θ (A.rootIndex (sixRows i) 6 (sixRows_ne_six i)) = 0 := by
      rw [← RootPairing.root_coroot_eq_pairing, ← A.coroot_eq, corootChar_sixRows]
      simp only [map_sum, map_smul, A.simpleCoroot_eq]
      apply Finset.sum_eq_zero
      intro j _
      change (if i.val ≤ j.val ∧ j.val < 6 then 1 else 0 : ℤ) •
        P.pairing θ (e.symm ((1 : Fin 8).succAbove j)).val = 0
      rw [hθ]
      by_cases hj : j.val < 6
      · have hj' : (1 : Fin 8).succAbove j ≠ 7 := by
          intro hh
          have hb : ∀ i : Fin 7, (1 : Fin 8).succAbove i = 7 ↔ i = 6 := by decide
          exact hj.not_ge ((hb j).mp hh ▸ le_rfl)
        rw [ite_eq_right hj', smul_zero]
      · rw [ite_eq_right (fun h => hj h.2), zero_smul]
    have hzwt (i : Fin 6) : ⁅z, A.lieMap (t i)⁆ = 0 ∧ killingForm k V z (A.lieMap (t i)) = 0 :=
      lies_and_pairs_zero_of_pairing_zero p hsym (hab i) hz
        (A.weight _ _ _ _ (mem_weightSpace_of_lieMatrix_single (lieMatrix_entry _ _ _)))
    have hcomm (i : Fin 6) : ⁅u, A.lieMap (t i)⁆ = 0 := by
      change ⁅Lie.targetMapLinear A.hom k X, Lie.targetMapLinear A.hom k (t i)⁆ = 0
      have h : ⁅X, t i⁆ = 0 := by
        apply lieMatrix_injective
        rw [lieMatrix_lie, map_zero, show lieMatrix X = Matrix.single 7 6 (1 : k) from
          lieMatrix_entry _ _ _, show lieMatrix (t i) = Matrix.single (sixRows i) 6 (1 : k)
          from lieMatrix_entry _ _ _]
        rw [Matrix.single_mul_single_of_ne (1 : k) 7 6 (sixRows i) (sixRows_ne_six i).symm 1,
          Matrix.single_mul_single_of_ne (1 : k) (sixRows i) 6 7 (by decide : (6 : Fin 8) ≠ 7) 1,
          sub_zero]
      rw [← Lie.targetMapLinear_lie, h, map_zero]
    have hpre (i : Fin 6) : ⁅u, A.lieMap (t' i)⁆ = -A.lieMap (t i) := by
      change ⁅Lie.targetMapLinear A.hom k X, Lie.targetMapLinear A.hom k (t' i)⁆ =
        -Lie.targetMapLinear A.hom k (t i)
      have h : ⁅X, t' i⁆ = -t i := by
        apply lieMatrix_injective
        rw [lieMatrix_lie, map_neg, show lieMatrix X = Matrix.single 7 6 (1 : k) from
          lieMatrix_entry _ _ _, show lieMatrix (t' i) = Matrix.single (sixRows i) 7 (1 : k)
          from lieMatrix_entry _ _ _, show lieMatrix (t i) = Matrix.single (sixRows i) 6 (1 : k)
          from lieMatrix_entry _ _ _]
        rw [Matrix.single_mul_single_of_ne (1 : k) _ _ _ (sixRows_ne_six i).symm,
          Matrix.single_mul_single_same, one_mul, zero_sub]
      rw [← Lie.targetMapLinear_lie, h, map_neg]
    refine ⟨?_, ?_, ?_, ⟨(-c⁻¹) • ∑ i, v i • A.lieMap (t' i), ?_⟩⟩
    · simp only [map_sum, map_smul, (hzwt _).2, smul_zero, Finset.sum_const_zero]
    · simp only [lie_sum, lie_smul, (hzwt _).1, smul_zero, Finset.sum_const_zero]
    · rw [← hc]
      simp only [smul_lie, lie_sum, lie_smul, hcomm, smul_zero, Finset.sum_const_zero]
    · rw [← hc, smul_lie, lie_smul, smul_smul, mul_neg, mul_inv_cancel₀ hc0, neg_smul,
        one_smul, lie_sum]
      simp only [lie_smul, hpre, smul_neg, Finset.sum_neg_distrib, neg_neg]

end TypeE8StandardA7

/-- The standard matrix model provides a seven-dimensional subspace of split
root-line vectors and the six-dimensional refinement for the normalized pair. -/
def TypeE8QuinticRootSubspacesStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : SplitPinning G)
    (e : p.base.support ≃ Fin 8), TypeE8StandardA7 p e →
    (∀ a b, p.rootDatum.pairing a b = p.rootDatum.pairing b a) →
    let L := Additive (lieKernel G k);
      (∃ U : Submodule k L, 7 ≤ Module.finrank k U ∧ ∀ x ∈ U, Lie.InSplitRootLine x) ∧
      ∀ (θ : p.rootIndex), (∀ i : Fin 8, p.rootDatum.pairing θ (e.symm i).val =
        if i = 7 then 1 else 0) → ∀ (z y : L),
        z ∈ weightSpace p.inclusion (p.rootDatum.root θ) →
        y ∈ weightSpace p.inclusion (-p.rootDatum.root (e.symm 7).val) → y ≠ 0 →
          ∃ (U W : Submodule k L), Module.finrank k W = 6 ∧ W ≤ U ∧ y ∈ U ∧
            (∀ x ∈ U, Lie.InSplitRootLine x) ∧ ∀ x ∈ W,
              killingForm k L z x = 0 ∧ ⁅z, x⁆ = 0 ∧ ⁅y, x⁆ = 0 ∧
                ∃ t : L, ⁅y, t⁆ = x

theorem typeE8QuinticRootSubspaces : TypeE8QuinticRootSubspacesStatement.{u} := by
  intro k _ _ G _ _ p e A hsym
  exact ⟨A.exists_rootLineSubspace, fun θ hθ z y hz hy hy0 =>
    A.exists_quinticRootSubspaces hsym θ hθ z y hz hy hy0⟩

end Langlands.GroupScheme
