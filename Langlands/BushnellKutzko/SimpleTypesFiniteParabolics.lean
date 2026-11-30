import Langlands.BushnellKutzko.LayerReductionTransport
import Langlands.Group.GL.BlockUnipotentCoordinates
import Langlands.Group.GL.ParabolicQuotient
import Langlands.Group.GL.SingletonBlocks
import Langlands.Group.GL.UpperBruhatCells
import Langlands.Group.GL.UpperTriangularMaximalSolvable
import Mathlib.Algebra.CharP.Reduced
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Sylow

/-! # Sylow normalizers and normal p-subgroups in finite general linear groups -/

noncomputable section

namespace Langlands.GeneralLinear

variable {k : Type*} [Field k] {n : ℕ}

open UpperTriangularMaximalSolvable
open BlockShape

private theorem singletonParabolic_eq : (singletons n).parabolic k = upperTriangularSubgroup n k :=
  Subgroup.ext (singletons_mem_parabolic_iff k)

/-- The normalizer of the upper unitriangular subgroup is the upper triangular group. -/
theorem normalizer_upperUnipotent_eq :
    Subgroup.normalizer (upperUnipotent n k : Set (GeneralLinear n k)) = upperTriangularSubgroup n k := by
  let U := upperUnipotent n k
  let N := Subgroup.normalizer (U : Set (GeneralLinear n k))
  have hUP : U ≤ (singletons n).parabolic k := by
    rw [singletonParabolic_eq]
    exact upperUnipotent_le_upperTriangular n k
  have hBN : upperTriangularSubgroup n k ≤ N := by
    rw [← singletonParabolic_eq]
    have heq : U.subgroupOf ((singletons n).parabolic k) = (singletons n).unipotentRadical k :=
      Subgroup.ext (fun g => (singletons_mem_unipotentRadical_iff k g).symm)
    let : (U.subgroupOf ((singletons n).parabolic k)).Normal := by
      rw [heq]
      infer_instance
    exact Subgroup.le_normalizer_of_normal_subgroupOf hUP
  apply le_antisymm _ hBN
  intro g hg
  obtain ⟨a, b, w, ha, hb, hfactor⟩ := fieldUpperBruhatFactorizationTheorem k n g
  have hp : permutation n k w ∈ N := by
    have hh := N.mul_mem (N.mul_mem (N.inv_mem (hBN ha)) hg) (N.inv_mem (hBN hb))
    simpa [hfactor, mul_assoc] using hh
  have hw : w = 1 := by
    by_contra hne
    obtain ⟨i, j, hij, hwji⟩ := exists_inversion w hne
    have hU : transvectionUnit i j hij.ne (1 : k) ∈ U := by
      refine ⟨transvection_mem_upper hij 1, fun a => ?_⟩
      have hne' : ¬ (i = a ∧ j = a) := fun h => hij.ne (h.1.trans h.2.symm)
      simp [transvectionUnit, Matrix.transvection, hne']
    have hc := (Subgroup.mem_normalizer_iff.mp hp (transvectionUnit i j hij.ne (1 : k))).mp hU
    have hl : transvectionUnit (w i) (w j) (w.injective.ne hij.ne) (1 : k) ∈ U := by
      simpa only [permutation_conjugate_transvection] using hc
    have hz := hl.1 hwji
    have hneq : w i ≠ w j := ne_of_gt hwji
    simp [transvectionUnit, Matrix.transvection, hneq] at hz
  rw [hfactor, hw, map_one, mul_one]
  exact mul_mem ha hb

variable [Finite k]

/-- Every standard block unipotent radical is a p-group in the field characteristic. -/
theorem BlockShape.isPGroup_unipotentRadical (B : BlockShape n) :
    IsPGroup (ringChar k) (B.unipotentRadical k) := by
  classical
  let := Fintype.ofFinite k
  let I := Σ ij : B.UpperPair, Σ _ : Fin (B.size ij.1.1), Fin (B.size ij.1.2)
  let e : B.unipotentRadical k ≃ (I → k) :=
    (B.radicalCoordinates k).trans
      ((Equiv.piCongrRight fun _ => (Equiv.piCurry fun _ _ => k).symm).trans
        (Equiv.piCurry fun _ _ => k).symm)
  obtain ⟨m, -, hm⟩ := FiniteField.card k (ringChar k)
  apply IsPGroup.of_card (n := (m : ℕ) * Nat.card I)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := k), hm, pow_mul]

private theorem pSubgroup_le_upperUnipotent (P : Subgroup (GeneralLinear n k))
    (hP : IsPGroup (ringChar k) P) (hPB : P ≤ upperTriangularSubgroup n k) :
    P ≤ upperUnipotent n k := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  intro g hg
  have hgB : g ∈ (singletons n).parabolic k :=
    (singletonParabolic_eq (k := k) (n := n)).symm ▸ hPB hg
  obtain ⟨r, hr⟩ := hP ⟨g, hg⟩
  have hpow : (⟨g, hgB⟩ : (singletons n).parabolic k) ^ (ringChar k ^ r) = 1 :=
    Subtype.ext (congrArg (fun x : P => (x : GeneralLinear n k)) hr)
  apply (singletons_mem_unipotentRadical_iff k ⟨g, hgB⟩).mp
  change (singletons n).leviProjection k ⟨g, hgB⟩ = 1
  funext i
  let z := ((singletons n).leviProjection k ⟨g, hgB⟩ i).det
  have hz : z ^ (ringChar k ^ r) = 1 := by
    let f := Matrix.GeneralLinearGroup.det.comp
      ((Pi.evalMonoidHom _ i).comp ((singletons n).leviProjection k))
    change f ⟨g, hgB⟩ ^ _ = 1
    simpa only [map_pow, map_one] using congrArg f hpow
  have hz' : (z : k) ^ ((ringChar k) ^ r) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun x : kˣ => (x : k)) hz
  have hz₁ := (ExpChar.pow_prime_pow_mul_eq_one_iff (ringChar k) r 1 (z : k)).mp
    (by simpa only [mul_one] using hz')
  apply Units.ext
  ext a b
  obtain rfl : b = a := Subsingleton.elim b a
  have hzero : b = 0 := Subsingleton.elim _ _
  subst b
  simpa only [pow_one, z, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one,
    Pi.one_apply, Units.val_one, Matrix.one_apply_eq] using hz₁

/-- The upper unitriangular subgroup is a Sylow subgroup in the field characteristic. -/
def upperUnipotentSylow (n : ℕ) (k : Type*) [Field k] [Finite k] :
    Sylow (ringChar k) (GeneralLinear n k) := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let U := upperUnipotent n k
  refine { U with
    isPGroup' := ((singletons n).isPGroup_unipotentRadical (k := k)).of_equiv
      (upperUnipotentEquivRadical (n := n) k).symm
    is_maximal' := fun {P} hP hUP => ?_ }
  have hPN : P ⊓ Subgroup.normalizer (U : Set (GeneralLinear n k)) ≤ U := by
    apply pSubgroup_le_upperUnipotent _ hP.to_inf_left
    rw [normalizer_upperUnipotent_eq]
    exact inf_le_right
  have hself : Subgroup.normalizer (U.subgroupOf P) = U.subgroupOf P := by
    apply le_antisymm _ Subgroup.le_normalizer
    rw [← Subgroup.subgroupOf_normalizer_eq hUP]
    exact fun x hx => hPN ⟨x.property, hx⟩
  let : _root_.Group.IsNilpotent P := hP.isNilpotent
  have htop : U.subgroupOf P = ⊤ :=
    normalizerCondition_iff_only_full_group_self_normalizing.mp
      (_root_.Group.normalizerCondition_of_isNilpotent (G := P)) _ hself
  exact le_antisymm (Subgroup.subgroupOf_eq_top.mp htop) hUP

@[simp] theorem upperUnipotentSylow_toSubgroup :
    (upperUnipotentSylow n k).toSubgroup = upperUnipotent n k := rfl

/-- Every standard parabolic contains the normalizer of this Sylow subgroup. -/
theorem BlockShape.normalizer_sylow_le_parabolic (B : BlockShape n) :
    Subgroup.normalizer ((upperUnipotentSylow n k).toSubgroup : Set (GeneralLinear n k)) ≤
      B.parabolic k := by
  rw [upperUnipotentSylow_toSubgroup, normalizer_upperUnipotent_eq]
  exact B.upperTriangularSubgroup_le_parabolic k

/-- A standard parabolic is generated by the Sylow normalizer and its block Levi. -/
theorem BlockShape.parabolic_eq_normalizer_sylow_sup_levi (B : BlockShape n) :
    B.parabolic k =
      Subgroup.normalizer ((upperUnipotentSylow n k).toSubgroup : Set (GeneralLinear n k)) ⊔
        B.leviSubgroup k := by
  apply le_antisymm _ (sup_le B.normalizer_sylow_le_parabolic (B.leviSubgroup_le_parabolic k))
  intro g hg
  have hg' : g ∈ (B.parabolic k : Set (GeneralLinear n k)) := hg
  rw [B.parabolic_eq_unipotent_mul_levi] at hg'
  obtain ⟨u, hu, m, hm, rfl⟩ := hg'
  let N := Subgroup.normalizer ((upperUnipotentSylow n k).toSubgroup : Set (GeneralLinear n k))
  have hN : N ≤ N ⊔ B.leviSubgroup k := le_sup_left
  have hM : B.leviSubgroup k ≤ N ⊔ B.leviSubgroup k := le_sup_right
  refine Subgroup.mul_mem _ (hN ?_) (hM hm)
  dsimp only [N]
  rw [upperUnipotentSylow_toSubgroup, normalizer_upperUnipotent_eq]
  rw [mem_upperTriangularSubgroup_iff]
  obtain ⟨hp, hd⟩ := (B.mem_unipotentSubgroup_iff k u).mp hu
  intro a b hba
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective a
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective b
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact (B.mem_parabolic_iff k u).mp hp i j a b hji
  · exact (hd j a b).trans (ite_eq_right (fun h => hba.ne (congrArg (B.index j) h.symm)))
  · exact (hba.not_gt (B.index_lt_index_of_block_lt hij a b)).elim

/-- A normal p-subgroup of finite GL is trivial by the opposite triangular subgroups. -/
theorem eq_bot_of_normal_isPGroup (P : Subgroup (GeneralLinear n k)) [P.Normal]
    (hP : IsPGroup (ringChar k) P) : P = ⊥ := by
  have hU : P ≤ upperUnipotent n k := hP.le_sylow_of_normal (upperUnipotentSylow n k)
  apply le_antisymm _ bot_le
  rw [← upperUnipotent_inf_lowerUnipotent n k]
  intro g hg
  exact ⟨hU hg, hU (Subgroup.Normal.conj_mem inferInstance g hg (weylLong n k))⟩

/-- The block unipotent radical is the largest normal p-subgroup of the parabolic. -/
theorem BlockShape.le_unipotentRadical_of_normal_isPGroup (B : BlockShape n)
    (P : Subgroup (B.parabolic k)) [P.Normal] (hP : IsPGroup (ringChar k) P) :
    P ≤ B.unipotentRadical k := by
  intro g hg
  change B.leviProjection k g = 1
  funext i
  let π := (Pi.evalMonoidHom (fun j => GeneralLinear (B.size j) k) i).comp (B.leviProjection k)
  have hπ : Function.Surjective π := by
    classical
    intro a
    let m : B.Levi k := Function.update 1 i a
    exact ⟨B.leviInParabolic k m, by simp [π, m]⟩
  let : (P.map π).Normal := (inferInstance : P.Normal).map π hπ
  have hbot := eq_bot_of_normal_isPGroup (P.map π) (hP.map π)
  have hm : π g ∈ P.map π := ⟨g, hg, rfl⟩
  rwa [hbot, Subgroup.mem_bot] at hm

open BushnellKutzko (generalLinearMapEquiv generalLinearMapEquiv_apply_apply)

variable {k' : Type*} [Field k'] [Finite k']

omit [Finite k] [Finite k'] in
private theorem map_upperUnipotent (γ : k ≃+* k') :
    (upperUnipotent n k).map (generalLinearMapEquiv γ n).toMonoidHom =
      upperUnipotent n k' := by
  ext g
  rw [Subgroup.map_equiv_eq_comap_symm', Subgroup.mem_comap,
    mem_upperUnipotent_iff, mem_upperUnipotent_iff]
  have hzero (x : k') : γ.symm x = 0 ↔ x = 0 := by
    rw [← (γ.symm.map_zero : γ.symm (0 : k') = 0), γ.symm.injective.eq_iff]
  have hone (x : k') : γ.symm x = 1 ↔ x = 1 := by
    rw [← (γ.symm.map_one : γ.symm (1 : k') = 1), γ.symm.injective.eq_iff]
  simp only [MulEquiv.coe_toMonoidHom, BushnellKutzko.generalLinearMapEquiv_symm_apply_apply,
    hzero, hone]

omit [Finite k] [Finite k'] in
private theorem map_levi_le (B : BlockShape n) (γ : k ≃+* k') :
    (B.leviSubgroup k).map (generalLinearMapEquiv γ n).toMonoidHom ≤ B.leviSubgroup k' := by
  rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
  refine ⟨fun i => generalLinearMapEquiv γ (B.size i) (m i), ?_⟩
  apply Units.ext
  ext a b
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective a
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective b
  change B.leviEmbedding k' _ (B.index i a) (B.index j b) =
    generalLinearMapEquiv γ n (B.leviEmbedding k m) (B.index i a) (B.index j b)
  rw [generalLinearMapEquiv_apply_apply]
  by_cases h : i = j
  · subst j
    rw [B.leviEmbedding_apply_same, B.leviEmbedding_apply_same, generalLinearMapEquiv_apply_apply]
  · rw [B.leviEmbedding_apply_ne _ _ _ _ h, B.leviEmbedding_apply_ne _ _ _ _ h, map_zero]

omit [Finite k] [Finite k'] in
private theorem map_levi_eq (B : BlockShape n) (γ : k ≃+* k') :
    (B.leviSubgroup k).map (generalLinearMapEquiv γ n).toMonoidHom = B.leviSubgroup k' := by
  apply le_antisymm (map_levi_le B γ)
  intro g hg
  have hh := map_levi_le B γ.symm ⟨g, hg, rfl⟩
  exact ⟨_, hh, (generalLinearMapEquiv γ n).apply_symm_apply g⟩

private theorem map_parabolic_eq (B : BlockShape n) (γ : k ≃+* k') :
    (B.parabolic k).map (generalLinearMapEquiv γ n).toMonoidHom = B.parabolic k' := by
  rw [B.parabolic_eq_normalizer_sylow_sup_levi (k := k),
    B.parabolic_eq_normalizer_sylow_sup_levi (k := k'), Subgroup.map_sup,
    map_levi_eq, upperUnipotentSylow_toSubgroup, upperUnipotentSylow_toSubgroup,
    Subgroup.map_equiv_normalizer_eq, map_upperUnipotent]

private theorem map_radical_le (B : BlockShape n) (e : B.parabolic k ≃* B.parabolic k')
    (hp : ringChar k = ringChar k') :
    (B.unipotentRadical k).map e.toMonoidHom ≤ B.unipotentRadical k' := by
  let : ((B.unipotentRadical k).map e.toMonoidHom).Normal :=
    (inferInstance : (B.unipotentRadical k).Normal).map _ e.surjective
  apply B.le_unipotentRadical_of_normal_isPGroup
  rw [← hp]
  exact (B.isPGroup_unipotentRadical (k := k)).map _

/-- A residue field isomorphism preserves cuspidality, using the Sylow normalizer
and the largest normal p-subgroup descriptions inside finite general linear groups. -/
theorem isCuspidal_comp_fieldEquiv (γ : k ≃+* k') {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GeneralLinear n k) W} (hρ : FiniteGeneralLinear.IsCuspidal ρ) :
    FiniteGeneralLinear.IsCuspidal (ρ.comp (generalLinearMapEquiv γ n).symm.toMonoidHom) := by
  let μ := generalLinearMapEquiv γ n
  let := γ.toRingHom.toAlgebra
  have hp : ringChar k = ringChar k' := Algebra.ringChar_eq k k'
  intro B hproper v hv
  have hmap := map_parabolic_eq B γ
  let e := (μ.subgroupMap (B.parabolic k)).trans (MulEquiv.subgroupCongr hmap)
  have hproper' : B.parabolic k ≠ ⊤ := by
    intro h
    apply hproper
    rw [← hmap, h]
    exact Subgroup.map_top_of_surjective μ.toMonoidHom μ.surjective
  apply hρ B hproper' v
  rintro _ ⟨u, hu, rfl⟩
  have he : e u ∈ B.unipotentRadical k' := map_radical_le B e hp ⟨u, hu, rfl⟩
  have hfix := hv (μ u.val) ⟨e u, he, rfl⟩
  change ρ (μ.symm (μ u.val)) v = v at hfix
  rwa [MulEquiv.symm_apply_apply] at hfix

end Langlands.GeneralLinear
