import Langlands.GroupScheme.Reductive.FullRootSpanCenter
import Langlands.GroupScheme.Reductive.SplitLeviGluingSimpleGeneration
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.IsogenyRootIndex
import Langlands.GroupScheme.Torus.StrictHenselianMaximalReduction
import Langlands.Ngo.GoodCharacteristicProof

/-! # A small-prime exclusion for the exponent of the semisimple centre -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralIsogeny

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

section Lattice

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum I X Y)

private theorem weyl_difference (w : P.weylGroup) (x : X) : x - w • x ∈ P.rootSpan ℤ := by
  obtain ⟨g, hg⟩ := w
  change x - g • x ∈ P.rootSpan ℤ
  induction hg using RootPairing.weylGroup.induction generalizing x with
  | mem i =>
    change x - P.reflection i x ∈ P.rootSpan ℤ
    rw [P.reflection_apply, sub_sub_cancel]
    exact (P.rootSpan ℤ).smul_mem _ (P.rootSpanMem ℤ i).property
  | one => simp
  | mul g h _ _ ihg ihh =>
    rw [mul_smul, ← sub_add_sub_cancel x (h • x) (g • h • x)]
    exact (P.rootSpan ℤ).add_mem (ihh _) (ihg _)

/-- The Weyl norm vanishes on a lattice in which the roots span up to finite index. -/
private theorem norm_zero [IsAddTorsionFree X] [Fintype P.weylGroup]
    [Finite (X ⧸ P.rootSpan ℤ)] (x : X) : P.weylGroupRootRep.norm x = 0 := by
  let ρ := P.weylGroupRootRep
  have hker : P.rootSpan ℤ ≤ LinearMap.ker ρ.norm := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    have h := ρ.norm_self_apply (RootPairing.weylGroup.ofIdx P i) (P.root i)
    change ρ.norm (P.reflection i (P.root i)) = ρ.norm (P.root i) at h
    rw [P.reflection_apply_self, map_neg] at h
    apply (nsmul_eq_zero_iff_right (by decide : (2 : ℕ) ≠ 0)).mp
    rw [two_nsmul, ← neg_add_cancel (ρ.norm (P.root i))]
    exact congrArg (· + ρ.norm (P.root i)) h.symm
  let m := Nat.card (X ⧸ P.rootSpan ℤ)
  have hx : m • x ∈ P.rootSpan ℤ := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (P.rootSpan ℤ).mkQ (m • x) = 0
    rw [map_nsmul, card_nsmul_eq_zero']
  have h := LinearMap.mem_ker.mp (hker hx)
  rw [map_nsmul] at h
  exact (nsmul_eq_zero_iff_right (show m ≠ 0 from Nat.card_pos.ne')).mp h

/-- The order of the Weyl group annihilates the finite quotient by the roots. -/
theorem weyl_smul_mem [Finite I] [IsAddTorsionFree X]
    [Finite (X ⧸ P.rootSpan ℤ)] (x : X) : Nat.card P.weylGroup • x ∈ P.rootSpan ℤ := by
  classical
  let := Ngo.finite_weylGroup P
  let := Fintype.ofFinite P.weylGroup
  rw [← sub_zero (Nat.card _ • x), ← norm_zero P x, Representation.norm,
    LinearMap.sum_apply, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun w _ => weyl_difference P w x

end Lattice

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}

/-- The bound by Lie dimension excludes the prime from the Weyl group order,
which kills the full scheme-theoretic centre. -/
theorem center_exponent [IsSepClosed K] [IsAffineHom G.X.hom] (hG : IsSemisimple G)
    {p : ℕ} (hp : p.Prime) (hd : Lie.dimension G < p) :
    ∃ n : ℕ, ¬ p ∣ n ∧ ∀ (U : Over (Spec (CommRingCat.of K))) (x : U ⟶ G.X),
      x ∈ (center G).carrier U → x ^ n = 1 := by
  classical
  have hR := hG.isConnectedReductive
  have := hR.smooth
  obtain ⟨T, i, hi, hT⟩ := exists_isMaximalTorus_isSplitTorus_of_isSepClosed G
  obtain ⟨J, hJ, P, hP, -⟩ := rootDatumExistence K G hR T hT i hi
  have : Finite (characterLattice T ⧸ P.rootSpan ℤ) := hG.finite_quotient_rootSpan hT hi.2.1 hP
  have := LeviGluing.isAddTorsionFree_of_rootDatum P
  have := hT.isAffineHom
  refine ⟨Nat.card P.weylGroup, ?_, ?_⟩
  · intro h
    have hdiv := Subgroup.card_dvd_of_injective _ (Ngo.weylGroupToPerm_injective P)
    rw [Nat.card_perm] at hdiv
    have hdim : Lie.dimension G = Lie.dimension T.toGrp + Nat.card J :=
      hP.finrank_lie_eq_torus_add_card hR hT hi
    exact (not_le.mpr hd) ((hp.dvd_factorial.mp (h.trans hdiv)).trans
      (hdim.symm ▸ Nat.le_add_left _ _))
  obtain ⟨Z, z, hz⟩ := schemeTheoreticCenterExistence K G hR
  have hself := maximalTorusCentralizer K G hR T i hi
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have hri : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨Over.mono_of_mono_left _, rfl⟩
  have hle : SubgroupFunctor.range z ≤ SubgroupFunctor.range i := by
    rw [← hself, hz.2]
    intro U g hg V a t
    exact hg V a (t ≫ i.hom.hom)
  let w := hri.liftOfLE z hle
  have hw : w ≫ i = z := hri.liftOfLE_comp z hle
  have hc : IsCentral (w ≫ i) := hw.symm ▸ hz.isCentral
  have : IsClosedImmersion z.hom.hom.left := hz.1
  have : IsAffineHom Z.X.hom := by rw [← Over.w z.hom.hom]; infer_instance
  have : IsAffine Z.X.left := isAffine_of_isAffineHom Z.X.hom
  let φ := characterLattice.pointCharacters T Z.X w.hom.hom
  let f : characterLattice T →ₗ[ℤ] Additive (Γ(Z.X.left, ⊤))ˣ :=
    (MonoidHom.toAdditiveRight φ).toIntLinearMap
  have hker : P.rootSpan ℤ ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hα : P.root j ∈ roots i := hP.2.1 ▸ ⟨j, rfl⟩
    have h := pointCharacters_root_eq_one_of_isCentral i w hc Z.X (𝟙 _) hα
    rw [Category.id_comp] at h
    change Additive.ofMul (φ (.ofAdd (P.root j))) = 0
    rw [show φ (.ofAdd (P.root j)) = 1 from h]
    rfl
  have hwone : w.hom.hom ^ Nat.card P.weylGroup = 1 := by
    apply (characterLattice.pointCharactersEquiv T hT Z.X).injective
    rw [_root_.map_pow, _root_.map_one]
    apply MonoidHom.ext
    intro χ
    rw [MonoidHom.pow_apply, MonoidHom.one_apply]
    have h := LinearMap.mem_ker.mp (hker (weyl_smul_mem P χ.toAdd))
    rw [map_nsmul] at h
    exact h
  intro U x hx
  rw [← hz.2] at hx
  obtain ⟨a, rfl⟩ := hx
  change (a ≫ z.hom.hom) ^ Nat.card P.weylGroup = 1
  rw [← hw, Grp.comp_hom_hom, ← MonObj.comp_pow, ← MonObj.pow_comp,
    hwone, MonObj.one_comp, MonObj.comp_one]

end Langlands.GroupScheme.IntegralIsogeny
