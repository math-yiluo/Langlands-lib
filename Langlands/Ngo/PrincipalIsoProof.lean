import Langlands.Ngo.PrincipalTransport
import Langlands.Ngo.PrincipalHeightProof
import Langlands.GroupScheme.Reductive.PinnedDynamicTransport
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.Algebra.GradedSl2SplittingProof

/-! # Transport of the principal data by an isomorphism of split pinnings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {p : SplitPinning G} {q : SplitPinning H}
  (i : SplitPinning.Iso p q)

include i in
/-- The maximum over all heights is unchanged, including the empty supremum. -/
theorem coxeterBound_eq_of_pinnedIso : coxeterBound p.base = coxeterBound q.base := by
  let := Fintype.ofFinite p.rootIndex
  let := Fintype.ofFinite q.rootIndex
  unfold coxeterBound
  rw [← Finset.map_univ_equiv i.indexEquiv, Finset.sup_map]
  simp only [Function.comp_def, Equiv.coe_toEmbedding, i.height_eq]

/-- The differential carries the pinned sum to the pinned sum. -/
theorem map_principalPlus :
    Lie.targetMapLinear i.groupIso.hom k (principalPlus p) = principalPlus q := by
  rw [principalPlus, map_sum, principalPlus]
  exact Fintype.sum_equiv (i.indexEquiv.subtypeEquiv i.simple_iff) _ _ i.rootVector_eq

/-- The image of the centralizer is the full centralizer. -/
theorem map_principalCentralizer :
    (principalCentralizer p).map (Lie.targetMapLinear i.groupIso.hom k) =
      principalCentralizer q := by
  ext y
  obtain ⟨x, rfl⟩ := (Lie.targetEquiv i.groupIso k).surjective y
  have hinj : Function.Injective (Lie.targetMapLinear i.groupIso.hom k) :=
    (Lie.targetEquiv i.groupIso k).injective
  simp only [Lie.targetEquiv_apply, Submodule.mem_map, hinj.eq_iff, exists_eq_right]
  change ⁅principalPlus p, x⁆ = 0 ↔ ⁅principalPlus q, Lie.targetMapLinear i.groupIso.hom k x⁆ = 0
  rw [← hinj.eq_iff, map_zero, Lie.targetMapLinear_lie, map_principalPlus i]

/-- Transport every height space, with the entire weight zero space in degree zero. -/
theorem map_principalGrade (n : ℤ) :
    (principalGrade p n).map (Lie.targetMapLinear i.groupIso.hom k) = principalGrade q n := by
  have hw := weightSpace_map_of_transport i.torusIso i.groupIso i.square
  by_cases hn : n = 0
  · subst n
    rw [principalGrade_zero_eq_weightSpace, principalGrade_zero_eq_weightSpace]
    simpa only [(characterLattice.congr i.torusIso).map_zero] using hw 0
  rw [principalGrade, ite_eq_right hn, principalGrade, ite_eq_right hn, Submodule.map_iSup]
  refine i.indexEquiv.iSup_congr fun a => ?_
  rw [i.height_eq, Submodule.map_iSup]
  apply iSup_congr
  intro _
  exact ((hw (p.rootDatum.root a)).trans (congrArg (weightSpace q.inclusion) (i.root_eq a))).symm

/-- The sum of positive coroots is natural for the full lattice congruence. -/
theorem map_principalCocharacter :
    cocharacterLattice.congr i.torusIso (principalCocharacter p) = principalCocharacter q := by
  let := Fintype.ofFinite p.rootIndex
  let := Fintype.ofFinite q.rootIndex
  have hsum (g : p.rootIndex → cocharacterLattice p.torus) :
      cocharacterLattice.congr i.torusIso (∑ a, g a) =
        ∑ a, cocharacterLattice.congr i.torusIso (g a) :=
    map_sum (cocharacterLattice.congr i.torusIso).toAddMonoidHom _ _
  unfold principalCocharacter
  rw [hsum]
  refine Fintype.sum_equiv i.indexEquiv _ _ fun a => ?_
  rw [i.height_eq]
  split
  · exact i.coroot_eq a
  · exact (cocharacterLattice.congr i.torusIso).map_zero

/-- Differentiating the transported cocharacter identifies the middle element. -/
theorem map_principalH :
    Lie.targetMapLinear i.groupIso.hom k (principalH p) = principalH q := by
  have he := i.cocharacter_comp (principalCocharacter p)
  rw [map_principalCocharacter i] at he
  unfold principalH
  rw [← he]
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Category.assoc _ _ _

private theorem map_mem_principalGrade_iff (n : ℤ) (x : Additive (lieKernel G k)) :
    Lie.targetMapLinear i.groupIso.hom k x ∈ principalGrade q n ↔ x ∈ principalGrade p n := by
  have hinj : Function.Injective (Lie.targetMapLinear i.groupIso.hom k) :=
    (Lie.targetEquiv i.groupIso k).injective
  rw [← map_principalGrade i n]
  simp only [Submodule.mem_map, hinj.eq_iff, exists_eq_right]

/-- A pinned isomorphism preserves and reflects the triple equations, including
membership in the two tangent spaces and the normalization for a torus. -/
theorem isPrincipalTriple_map_iff (h f : Additive (lieKernel G k)) :
    IsPrincipalTriple q (Lie.targetMapLinear i.groupIso.hom k h)
      (Lie.targetMapLinear i.groupIso.hom k f) ↔ IsPrincipalTriple p h f := by
  have hinj : Function.Injective (Lie.targetMapLinear i.groupIso.hom k) :=
    (Lie.targetEquiv i.groupIso k).injective
  have ht := map_mem_principalGrade_iff i 0 h
  rw [principalGrade, ite_eq_left rfl, principalGrade, ite_eq_left rfl] at ht
  have hd : Lie.targetMapLinear i.groupIso.hom k h ∈ (derivedSubgroup H).lie k ↔
      h ∈ (derivedSubgroup G).lie k := by
    rw [← derivedSubgroup_comap_iso i.groupIso]
    rfl
  have hempty : IsEmpty q.rootIndex ↔ IsEmpty p.rootIndex :=
    ⟨fun he => ⟨fun a => he.false (i.indexEquiv a)⟩,
     fun he => ⟨fun a => he.false (i.indexEquiv.symm a)⟩⟩
  have hf : Lie.targetMapLinear i.groupIso.hom k f = 0 ↔ f = 0 :=
    map_eq_zero_iff _ hinj
  unfold IsPrincipalTriple
  simp only [ht, hd, ← map_principalPlus i, ← Lie.targetMapLinear_lie, ← map_smul,
    hinj.eq_iff, hempty, hf]

/-- If degree `-n` occurs for positive `n`, an opposite root of height `n`
forces `n` to be strictly below the Coxeter bound. -/
private theorem lt_bound_of_negative_grade {n : ℕ} (hn : 0 < n)
    {x : Additive (lieKernel G k)} (hx : x ∈ principalGrade p (-(n : ℤ))) (hne : x ≠ 0) :
    n < coxeterBound p.base := by
  let := Fintype.ofFinite p.rootIndex
  by_contra! h
  have hbot : principalGrade p (-(n : ℤ)) = ⊥ := by
    rw [principalGrade, ite_eq_right (by omega)]
    refine bot_unique (iSup₂_le fun a ha => ?_)
    have hb : (p.base.height (p.rootDatum.reflectionPerm a a) + 1).toNat ≤ coxeterBound p.base :=
      Finset.le_sup (f := fun j => (p.base.height j + 1).toNat) (Finset.mem_univ _)
    have hneg : p.base.height (p.rootDatum.reflectionPerm a a) = -p.base.height a :=
      p.base.height_reflectionPerm_self a
    rw [hneg, ha] at hb
    omega
  rw [hbot, Submodule.mem_bot] at hx
  exact hne hx

/-- Iterating the lowering operator on a primitive vector of weight `-2`
would give a nonzero vector in each successive negative degree. The induction
starts at an arbitrary step `n` of this sequence, with the two scalar identities
that the preceding steps give. -/
private theorem lowering_vanishes (hc : GoodCharacteristic k p.base)
    {h f : Additive (lieKernel G k)} (hf : f ∈ principalGrade p (-1))
    (hhf : ⁅h, f⁆ = (-2 : k) • f) (hef : ⁅principalPlus p, f⁆ = h)
    (m n : ℕ) (hn : 0 < n) (hm : coxeterBound p.base ≤ m + n)
    (x : Additive (lieKernel G k)) (hx : x ∈ principalGrade p (-(n : ℤ)))
    (hhx : ⁅h, x⁆ = (-2 * (n : k)) • x)
    (hfex : ⁅f, ⁅principalPlus p, x⁆⁆ = (-((n : k) - 1) * n) • x) : x = 0 := by
  induction m generalizing n x with
  | zero =>
    by_contra hne
    have := lt_bound_of_negative_grade hn hx hne
    omega
  | succ m ih =>
    by_contra hne
    have hlt := lt_bound_of_negative_grade hn hx hne
    have hnext : ⁅principalPlus p, ⁅f, x⁆⁆ = (-(n : k) * (n + 1)) • x := by
      rw [leibniz_lie, hef, hhx, hfex, ← add_smul]
      congr 1
      ring
    have hy : ⁅f, x⁆ = 0 := by
      refine ih (n + 1) (by omega) (by omega) ⁅f, x⁆ ?_ ?_ ?_
      · convert lie_mem_principalGrade p hf hx using 2
        omega
      · rw [leibniz_lie, hhf, hhx, smul_lie, lie_smul, ← add_smul, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      · rw [hnext, lie_smul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have h₁ : (n : k) ≠ 0 := Algebra.IsGradedSl2.cast_ne_zero hc hn (by omega)
    have h₂ : (n : k) + 1 ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        Algebra.IsGradedSl2.cast_ne_zero hc (j := n + 1) (by omega) (by omega)
    rw [hy, lie_zero] at hnext
    exact smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₁) h₂) hne hnext.symm

/-- With the same middle element, homogeneous lowering elements coincide under
the characteristic bound. This implication only uses a supplied pair of triples. -/
theorem principalMinus_unique_of_grade (hc : GoodCharacteristic k p.base)
    {h f g : Additive (lieKernel G k)} (hf : f ∈ principalGrade p (-1))
    (ht : IsPrincipalTriple p h f) (hg : g ∈ principalGrade p (-1))
    (hu : IsPrincipalTriple p h g) : f = g := by
  obtain ⟨-, -, -, hhf, hef, -⟩ := ht
  obtain ⟨-, -, -, hhg, heg, -⟩ := hu
  apply sub_eq_zero.mp
  refine lowering_vanishes hc hf hhf hef (coxeterBound p.base) 1 (by omega) (by omega)
    (f - g) ?_ ?_ ?_
  · simpa only [Nat.cast_one] using (principalGrade p (-1)).sub_mem hf hg
  · rw [lie_sub, hhf, hhg, ← smul_sub, Nat.cast_one, mul_one]
  · rw [lie_sub, hef, heg, sub_self, lie_zero, Nat.cast_one, sub_self, neg_zero, zero_mul, zero_smul]

/-- The differential transports the chosen homogeneous lowering vector. If the
set of solutions is empty on either side, both choices are zero. -/
theorem map_principalMinus (hc : GoodCharacteristic k p.base) :
    Lie.targetMapLinear i.groupIso.hom k (principalMinus p) = principalMinus q := by
  have hw (f : Additive (lieKernel G k)) :
      (Lie.targetMapLinear i.groupIso.hom k f ∈ principalGrade q (-1) ∧
        IsPrincipalTriple q (principalH q) (Lie.targetMapLinear i.groupIso.hom k f)) ↔
      f ∈ principalGrade p (-1) ∧ IsPrincipalTriple p (principalH p) f := by
    rw [map_mem_principalGrade_iff, ← map_principalH i, isPrincipalTriple_map_iff]
  unfold principalMinus
  by_cases hp : ∃ f ∈ principalGrade p (-1), IsPrincipalTriple p (principalH p) f
  · have hq : ∃ g ∈ principalGrade q (-1), IsPrincipalTriple q (principalH q) g :=
      ⟨_, (hw hp.choose).mpr hp.choose_spec⟩
    have h₁ := (hw hp.choose).mpr hp.choose_spec
    rw [dite_eq_left hp, dite_eq_left hq]
    rw [GoodCharacteristic, coxeterBound_eq_of_pinnedIso i] at hc
    exact principalMinus_unique_of_grade hc h₁.1 h₁.2 hq.choose_spec.1 hq.choose_spec.2
  · have hq : ¬∃ g ∈ principalGrade q (-1), IsPrincipalTriple q (principalH q) g := by
      rintro ⟨g, hg⟩
      obtain ⟨f, rfl⟩ := (Lie.targetEquiv i.groupIso k).surjective g
      exact hp ⟨f, (hw f).mp hg⟩
    rw [dite_eq_right hp, dite_eq_right hq, map_zero]

/-- The principal data are natural for all pinned isomorphisms. -/
theorem principalIso : PrincipalIsoStatement.{u} := by
  intro k _ G H _ _ p q i
  refine ⟨?_, map_principalPlus i, map_principalCentralizer i, map_principalGrade i,
    fun hc => ⟨map_principalH i, map_principalMinus i hc⟩⟩
  rw [GoodCharacteristic, GoodCharacteristic, coxeterBound_eq_of_pinnedIso i]

end Langlands.Ngo
