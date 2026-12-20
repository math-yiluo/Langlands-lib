import Langlands.Endoscopy.Weighted.PinnedReflection
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.Endoscopy.Weighted.KostantLiftUnique
import Langlands.Ngo.CameralToralPart

/-! # The pinned orbit for invertible Weyl order -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000

namespace PinnedOrbit

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}

section Torus

variable {T : CommGroupScheme (Spec (CommRingCat.of k))}

private theorem constant_term (χ : characterLattice T) (ξ : lieKernel T.toGrp k) :
    (Lie.characterValue χ ξ.val : DualNumber k).fst = 1 := by
  have h := SplitCharacterPoint.value_affineMap (TrivSqZeroExt.fstHom k k k) χ ξ.val
  change (SplitCharacterPoint.value χ (Lie.reduction T.toGrp ξ.val) : k) = _ at h
  have he : Lie.reduction T.toGrp ξ.val = 1 := ξ.property
  rw [he, SplitCharacterPoint.value, MonObj.one_comp, map_one] at h
  exact h.symm

/-- The character coefficient on a sum with a scaled cocharacter tangent. -/
private theorem differential (χ : characterLattice T) (ξ : lieKernel T.toGrp k)
    (ν : cocharacterLattice T) (t : k) :
    (Lie.characterValue χ (ξ * lieKernelScale T.toGrp t (Lie.cocharacterTangent ν)).val :
      DualNumber k).snd = (Lie.characterValue χ ξ.val : DualNumber k).snd +
        t * (latticePairing T χ ν : k) := by
  let eta := lieKernelScale T.toGrp t (Lie.cocharacterTangent ν)
  have hs : (Lie.characterValue χ eta.val : DualNumber k).snd = t * (latticePairing T χ ν : k) := by
    have h := SplitCharacterPoint.value_affineMap
      (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of k) t) χ
      (Lie.cocharacterTangent ν).val
    refine (congrArg TrivSqZeroExt.snd h).trans ?_
    refine (GeneralLinear.DualNumber.epsilonScale_snd t
      (Lie.characterValue χ (Lie.cocharacterTangent ν).val)).trans ?_
    change t * (Lie.characterValue χ (Lie.cocharacterTangent ν).val : DualNumber k).snd = _
    rw [Lie.characterValue_cocharacterTangent_snd]
  have hm : Lie.characterValue χ (ξ * eta).val =
      Lie.characterValue χ ξ.val * Lie.characterValue χ eta.val := by
    rw [Subgroup.coe_mul, Lie.characterValue, Lie.characterValue, Lie.characterValue,
      MonObj.mul_comp, map_mul]
  rw [hm, Units.val_mul, TrivSqZeroExt.snd_mul, constant_term, constant_term,
    MulOpposite.op_one, one_smul, one_smul, hs, add_comm]

end Torus

private theorem reflected (z z' : RegularCartan p) (a : p.base.support)
    (h : z'.x = z.x.comp (toralAction k p.rootDatum (RootPairing.weylGroup.ofIdx p.rootDatum a))) :
    z'.vector = z.vector - z.x (toralLinear k (p.rootDatum.root a)) • corootH p a := by
  let := p.isSplitTorus.isAffineHom
  let t := z.x (toralLinear k (p.rootDatum.root a))
  let ν := p.rootDatum.coroot a
  let eta := z.ξ * lieKernelScale p.torus.toGrp (-t) (Lie.cocharacterTangent ν)
  have ht : IsToralTangent eta z'.x := by
    intro χ
    rw [h, AlgHom.comp_apply, toralAction_linear, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply]
    change z.x (toralLinearMap k (characterLattice p.torus) _) = _
    rw [map_sub, map_zsmul, map_sub, map_zsmul, toralLinearMap_apply, toralLinearMap_apply,
      z.tangent χ, zsmul_eq_mul, differential]
    have he : p.rootDatum.coroot' a χ = latticePairing p.torus χ ν := by
      rw [← p.isRootDatum.1]; rfl
    rw [he]
    unfold t
    ring
  have he := IsToralTangent.eq_of_isSplitTorus p.isSplitTorus z'.tangent ht
  rw [RegularCartan.vector, he, corootH_eq]
  change Lie.targetMapLinear p.inclusion k (Additive.ofMul z.ξ +
    (-t) • Additive.ofMul (Lie.cocharacterTangent ν)) = _
  rw [map_add, map_smul, neg_smul, ← sub_eq_add_neg]
  rfl

open RootPairing in
/-- A multiplicatively closed property follows from its simple reflection cases. -/
private theorem by_simple {J M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Finite J] (P : RootDatum J M N) [P.IsReduced] (b : P.Base) (Q : P.weylGroup → Prop)
    (hone : Q 1) (hmul : ∀ x y, Q x → Q y → Q (x * y))
    (hs : ∀ i ∈ b.support, Q (weylGroup.ofIdx P i)) (w : P.weylGroup) : Q w := by
  have href (i j : J) (hi : Q (weylGroup.ofIdx P i)) (hj : Q (weylGroup.ofIdx P j)) :
      Q (weylGroup.ofIdx P (P.reflectionPerm j i)) := by
    have he : weylGroup.ofIdx P (P.reflectionPerm j i) =
        weylGroup.ofIdx P j * weylGroup.ofIdx P i * weylGroup.ofIdx P j := by
      apply Subtype.ext
      apply RootPairing.Equiv.weightHom_injective P
      change RootPairing.Equiv.weightHom P (RootPairing.Equiv.reflection P _) =
        RootPairing.Equiv.weightHom P (RootPairing.Equiv.reflection P j *
          RootPairing.Equiv.reflection P i * RootPairing.Equiv.reflection P j)
      simp only [map_mul, RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.reflection_weightEquiv]
      exact P.reflection_reflectionPerm
    rw [he]
    exact hmul _ _ (hmul _ _ hj hi) hj
  have hall (i : J) : Q (weylGroup.ofIdx P i) :=
    b.induction_reflect i (p := fun j => Q (weylGroup.ofIdx P j))
      (fun j h => href j j h h) hs (fun j l h hl => href j l h (hs l hl))
  exact weylGroup.induction P (pred := fun x h => Q ⟨x, h⟩) hall hone
    (fun x y hx hy => hmul ⟨x, hx⟩ ⟨y, hy⟩) w.property

/-- The Cartan algebra action preserves the nonvanishing of all root forms. -/
private theorem translate (z : RegularCartan p) (w : p.rootDatum.weylGroup) :
    ∃ y : RegularCartan p, y.x = z.x.comp (toralAction k p.rootDatum w) := by
  obtain ⟨ξ, hξ⟩ := exists_isToralTangent p.isSplitTorus (z.x.comp (toralAction k p.rootDatum w))
  refine ⟨⟨ξ, _, hξ, ?_⟩, rfl⟩
  intro i
  rw [AlgHom.comp_apply, toralAction_linear, RootPairing.weylGroup_apply_root]
  exact z.regular _

private theorem transition (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (r : KostantRootMaps p c) (w : p.rootDatum.weylGroup) :
    ∀ z z' : RegularCartan p, z'.x = z.x.comp (toralAction k p.rootDatum w) →
      InPinnedCell p r.lowering z.vector (z'.vector + r.lowering) := by
  let := p.isReduced
  refine by_simple p.rootDatum p.base (fun v => ∀ z z' : RegularCartan p,
    z'.x = z.x.comp (toralAction k p.rootDatum v) →
      InPinnedCell p r.lowering z.vector (z'.vector + r.lowering)) ?_ ?_ ?_ w
  · intro z z' h
    rw [map_one] at h
    change z'.x = z.x at h
    have ht := z'.tangent
    rw [h] at ht
    have he := IsToralTangent.eq_of_isSplitTorus p.isSplitTorus ht z.tangent
    refine ⟨1, (kostantUPlus p).one_mem, ?_⟩
    rw [map_one, Module.End.one_apply, RegularCartan.vector, RegularCartan.vector, he]
  · intro v u hv hu z z' h
    obtain ⟨y, hy⟩ := translate z v
    apply (InPinnedCell.iff_of_transition (hv z y hy)).mpr
    apply hu y z'
    rw [hy, h, map_mul]
    rfl
  · intro i hi z z' h
    rw [reflected z z' ⟨i, hi⟩ h]
    exact simple hw r z ⟨i, hi⟩

/-- Conjugate the stabilizer back to the torus by the negative point. -/
private theorem unique (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (z : RegularCartan p) {f : Additive (lieKernel G k)}
    (hv : ∃ v ∈ kostantUMinus p, adjoint G k v z.vector = z.vector + f)
    {u u' : Lie.AffinePoints G k} (hu : u ∈ kostantUPlus p) (hu' : u' ∈ kostantUPlus p)
    (he : adjoint G k u (z.vector + f) = adjoint G k u' (z.vector + f)) : u = u' := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨v, hv, hv'⟩ := hv
  have hfix : adjoint G k ((u * v)⁻¹ * (u' * v)) z.vector = z.vector := by
    have h : adjoint G k (u' * v) z.vector = adjoint G k (u * v) z.vector := by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hv', he]
    rw [map_mul, Module.End.mul_apply, h, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply]
  have ht : (u * v)⁻¹ * (u' * v) ∈
      (Dynamic.parabolic (Dynamic.oppositeCocharacter p.positiveGm)).carrier _ := by
    apply Dynamic.centralizer_le_parabolic
    rw [Dynamic.centralizer_oppositeCocharacter, p.centralizer_positiveGm]
    exact GeometricLie.mem_range_of_toralVector_fixed p hw z.tangent z.discriminant_unit hfix
  apply inv_mul_eq_one.mp
  apply Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic
    (Dynamic.oppositeCocharacter p.positiveGm)
  · rw [Dynamic.oppositeCocharacter_oppositeCocharacter]
    exact (kostantUPlus p).mul_mem ((kostantUPlus p).inv_mem hu) hu'
  · rw [show u⁻¹ * u' = v * ((u * v)⁻¹ * (u' * v)) * v⁻¹ by group]
    exact mul_mem (mul_mem (Dynamic.unipotent_le_parabolic _ _ hv) ht)
      (inv_mem (Dynamic.unipotent_le_parabolic _ _ hv))

end PinnedOrbit

/-- The regular shifted Cartan orbit under the Weyl-order hypothesis. -/
theorem pinnedCell : PinnedCellStatement.{u} := by
  intro k _ G _ p hw c hc
  refine ⟨PinnedOrbit.rootMaps hw hc, ?_⟩
  intro r z
  have hv := PinnedOrbit.negative p z r
  refine ⟨hv, ?_⟩
  rintro z' ⟨w, h⟩
  obtain ⟨u, hu, he⟩ := PinnedOrbit.transition hw r w z z' h
  refine ⟨u, ⟨hu, he⟩, ?_⟩
  rintro u' ⟨hu', he'⟩
  exact PinnedOrbit.unique hw z hv hu' hu (he'.trans he.symm)

end Langlands.Endoscopy.Weighted
