import Langlands.GroupScheme.Lie.TorusAdjointWeights
import Langlands.GroupScheme.Lie.RankOneRootBrackets
import Langlands.GroupScheme.Lie.SelfCentralizing
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Reductive.RootReducednessProof
import Langlands.GroupScheme.Rational.IndependentWeightProductProof

/-! # The adjoint roots of a split maximal torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.GroupScheme.Lie

variable {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.toGrp.X.hom]
    (i : T.toGrp ⟶ G) [Mono i.hom.hom]

local notation "L" => Additive (lieKernel G k)
local notation "H" => LieHom.range (targetMapLieHom i k)

omit [IsAffineHom T.toGrp.X.hom] in
private theorem fst_characterValue_tangent (χ : characterLattice T)
    (x : Additive (lieKernel T.toGrp k)) :
    (characterValue χ x.toMul.val : DualNumber k).fst = 1 := by
  let y := targetMap (CommGroupScheme.groupHom χ) k x.toMul
  have hy : reduction (Gm (Spec (CommRingCat.of k))).toGrp y.val = 1 := y.property
  have h := Gm.affineUnitsEquiv_naturality (CommRingCat.of k)
    (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)) y.val
  change Gm.affineUnitsEquiv _ _ (reduction (Gm (Spec (CommRingCat.of k))).toGrp y.val) =
    _ at h
  rw [hy, map_one] at h
  exact (congrArg (fun z : kˣ => z.val) h).symm

set_option maxHeartbeats 800000 in
/-- Negating an algebraic character negates its differentiated weight. -/
theorem torusWeightDifferential_neg (χ : characterLattice T) :
    torusWeightDifferential i (-χ) = -torusWeightDifferential i χ := by
  funext Y
  obtain ⟨x, hx⟩ := Y.property
  have hY : Y = ⟨targetMapLinear i k x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  rw [hY, Pi.neg_apply, torusWeightDifferential_targetMap, torusWeightDifferential_targetMap]
  have hmul : characterValue χ x.toMul.val * characterValue (-χ) x.toMul.val = 1 := by
    rw [← IndependentWeightProduct.characterValue_add, add_neg_cancel, characterValue_zero]
  have h := congrArg (fun z : (DualNumber k)ˣ => z.val.snd) hmul
  rw [Units.val_mul, TrivSqZeroExt.snd_mul, fst_characterValue_tangent,
    fst_characterValue_tangent] at h
  exact eq_neg_of_add_eq_zero_left (by
    simpa only [MulOpposite.op_one, one_smul, Units.val_one, TrivSqZeroExt.snd_one] using h)

variable [LocallyOfFiniteType G.X.hom] [CharZero k]

set_option maxHeartbeats 1200000 in
/-- The zero adjoint weight space is the differential range of a maximal torus. -/
theorem adjointWeightSpace_zero_eq_torusRange (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i) :
    (LieModule.weightSpace L (0 : H → k)).toSubmodule = (H).toSubmodule := by
  have hzero := adjointWeightSpace_eq_torusWeightSpace i hT 0
  rw [torusWeightDifferential_zero] at hzero
  rw [hzero]
  let v := zeroWeightMap i
  have hv := zeroWeightMap_surjective_of_selfCentralizing i (maximalTorusCentralizer k G hG T i hi)
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := hv ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro x ⟨y, rfl⟩
    exact (v y).property

set_option maxHeartbeats 1000000 in
/-- A nonzero simultaneous adjoint weight with nonzero weight space differentiates a root. -/
theorem exists_root_of_adjointWeight (hT : IsSplitTorus T.toGrp)
    {ω : H → k} (hω : ω ≠ 0) (hw : LieModule.weightSpace L ω ≠ ⊥) :
    ∃ χ ∈ roots i, torusWeightDifferential i χ = ω := by
  obtain ⟨χ, rfl⟩ := exists_torusWeightDifferential_of_ne_bot i hT hw
  refine ⟨χ, ⟨?_, ?_⟩, rfl⟩
  · intro h
    exact hω (h.symm ▸ torusWeightDifferential_zero i)
  · intro heq
    apply hw
    apply LieSubmodule.toSubmodule_injective
    rw [adjointWeightSpace_eq_torusWeightSpace i hT, heq]
    rfl

omit [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 1400000 in
/-- Two algebraic root differentials which are proportional over the base field have
proportionality factor \(1\) or \(-1\). -/
theorem adjointRoot_smul_eq_one_or_neg_one (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i)
    {α β : characterLattice T} (ha : α ∈ roots i) (hb : β ∈ roots i)
    {c : k} (hc : torusWeightDifferential i β = c • torusWeightDifferential i α) :
    c = 1 ∨ c = -1 := by
  obtain ⟨n, hn, ν₀, hν₀⟩ := hT.exists_pairing_eq_pos ha.1
  let a := latticePairing T α ν₀
  let b := latticePairing T β ν₀
  have ha₀ : a ≠ 0 := hν₀.trans_ne (Int.natCast_ne_zero.mpr hn.ne')
  have hpair (ν : cocharacterLattice T) :
      (latticePairing T β ν : k) = c * (latticePairing T α ν : k) := by
    have h := congrFun hc
      (⟨targetMapLinear i k (Additive.ofMul (cocharacterTangent ν)), ⟨_, rfl⟩⟩ : H)
    simpa only [Pi.smul_apply, smul_eq_mul, torusWeightDifferential_cocharacter] using h
  have hcross (ν : cocharacterLattice T) :
      b * latticePairing T α ν + (-a) * latticePairing T β ν = 0 := by
    apply Int.cast_injective (α := k)
    push_cast
    change (latticePairing T β ν₀ : k) * (latticePairing T α ν : k) +
      -(latticePairing T α ν₀ : k) * (latticePairing T β ν : k) = 0
    rw [hpair ν₀, hpair ν]
    ring
  have hrel : b • α + (-a) • β = 0 := by
    by_contra hne
    obtain ⟨m, hm, ν, hν⟩ := hT.exists_pairing_eq_pos hne
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      zsmul_eq_mul, Int.cast_id, hcross ν] at hν
    exact (Int.natCast_ne_zero.mpr hm.ne') hν.symm
  have hdep : ¬ LinearIndependent ℤ ![α, β] := fun hind =>
    (neg_ne_zero.mpr ha₀) ((LinearIndependent.pair_iff.mp hind) b (-a) hrel).2
  have haK : (a : k) ≠ 0 := Int.cast_ne_zero.mpr ha₀
  rcases rootReducedness k G hG T hT i hi α ha β hb hdep with h | h
  · have h₁ := hpair ν₀
    rw [← h] at h₁
    exact Or.inl (mul_right_cancel₀ haK (h₁.symm.trans (one_mul _).symm))
  · have hβ : β = -α := by rw [h, neg_neg]
    have h₁ := hpair ν₀
    rw [hβ, map_neg, LinearMap.neg_apply, Int.cast_neg] at h₁
    exact Or.inr (mul_right_cancel₀ haK (h₁.symm.trans (neg_one_mul _).symm))

set_option maxHeartbeats 1600000 in
/-- A root of a split maximal torus has opposite adjoint root vectors with bracket
in the torus Lie algebra and root value two. -/
theorem exists_adjointRootTriple [IsAlgClosed k] (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i)
    {χ : characterLattice T} (hχ : χ ∈ roots i) :
    ∃ e ∈ LieModule.weightSpace L (torusWeightDifferential i χ),
      ∃ f ∈ LieModule.weightSpace L (-torusWeightDifferential i χ),
        ∃ h : H, ⁅e, f⁆ = (h : L) ∧ torusWeightDifferential i χ h = 2 := by
  obtain ⟨e, he, f, hf, he₀, hbracket⟩ := exists_normalizedRootVectors hG hT i hi hχ
  have he' := mem_adjointWeightSpace_of_mem_torusWeightSpace i he
  have hf' := mem_adjointWeightSpace_of_mem_torusWeightSpace i hf
  rw [torusWeightDifferential_neg] at hf'
  have heW (Y : H) : ⁅(Y : L), e⁆ = torusWeightDifferential i χ Y • e :=
    (LieModule.mem_weightSpace _ _).mp he' Y
  have hfW (Y : H) : ⁅(Y : L), f⁆ = -torusWeightDifferential i χ Y • f :=
    (LieModule.mem_weightSpace _ _).mp hf' Y
  have hef : ⁅e, f⁆ ∈ LieModule.weightSpace L (0 : H → k) := by
    apply (LieModule.mem_weightSpace _ _).mpr
    intro Y
    change ⁅(Y : L), ⁅e, f⁆⁆ = (0 : k) • ⁅e, f⁆
    rw [leibniz_lie, heW, hfW, smul_lie, lie_smul, neg_smul, add_neg_cancel, zero_smul]
  have hH : ⁅e, f⁆ ∈ (H).toSubmodule := by
    rw [← adjointWeightSpace_zero_eq_torusRange i hG hT hi]
    exact hef
  let h : H := ⟨⁅e, f⁆, hH⟩
  refine ⟨e, he', f, hf', h, rfl, ?_⟩
  have hw : ⁅⁅e, f⁆, e⁆ = torusWeightDifferential i χ h • e := heW h
  rw [hbracket] at hw
  have hsub : (torusWeightDifferential i χ h - 2) • e = 0 := by
    rw [sub_smul, ← hw, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he₀)

end Langlands.GroupScheme.Lie
