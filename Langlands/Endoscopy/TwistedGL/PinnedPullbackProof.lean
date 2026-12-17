import Langlands.Endoscopy.TwistedGL.PinnedPullback
import Langlands.Endoscopy.PinnedTwist
import Langlands.Group.GL.BlockLeviPart
import Langlands.LocalField.PadicResidueNormalization
import Langlands.LocalField.RingEquivTransport
import Langlands.Representation.Induction.InverseTranspose
import Langlands.Representation.Induction.OppositeProductReversalProof
import Langlands.Representation.Induction.SmoothModuleTransport

/-! # Pullback of normalized product induction under the pinned GL twist -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear NormalizedIntertwining
open scoped NNReal

universe u v z

namespace PinnedPullback

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ} (B : BlockShape n)

local notation "T" => F.canonicalTopologicalData

private theorem revCoord (i : Fin B.length) (a : Fin (B.size i.rev)) :
    (B.reverse.index i a).rev = B.index i.rev a.rev := by
  apply Fin.ext
  erw [Fin.val_rev, B.reverse.val_index_eq_blockOffset, B.val_index_eq_blockOffset,
    Fin.val_rev a]
  have h := B.blockOffset_reverse_add (i.val + 1) i.isLt
  rw [B.reverse.blockOffset_succ (k := i.val) i.isLt] at h
  change B.reverse.blockOffset i + B.size i.rev + B.blockOffset i.rev = n at h
  have ha : (a : ℕ) < B.size i.rev := a.isLt
  omega

private theorem mem_iff (g : GeneralLinear n F.Carrier) :
    g ∈ B.parabolic F.Carrier ↔ glTwist c n hc g ∈ B.reverse.parabolic F.Carrier := by
  rw [← (B.parabolic F.Carrier).inv_mem_iff, B.mem_parabolic_iff, B.reverse.mem_parabolic_iff]
  constructor
  · intro h i j a b hij
    erw [glTwist_entry, revCoord, revCoord, h j.rev i.rev b.rev a.rev (Fin.rev_lt_rev.mpr hij),
      map_zero, mul_zero]
  · intro h i j a b hij
    obtain ⟨i, rfl⟩ := Fin.rev_surjective i
    obtain ⟨j, rfl⟩ := Fin.rev_surjective j
    have he := h j i b.rev a.rev (Fin.rev_lt_rev.mp hij)
    erw [glTwist_entry, revCoord, revCoord, Fin.rev_rev, Fin.rev_rev] at he
    simpa using he

private theorem projection (x : B.parabolic F.Carrier) (y : B.reverse.parabolic F.Carrier)
    (hy : y.val = glTwist c n hc x.val) (i : Fin B.length) :
    B.reverse.leviProjection F.Carrier y i =
      glTwist c (B.size i.rev) hc (B.leviProjection F.Carrier x i.rev) := by
  apply Units.ext
  ext a b
  erw [B.reverse.leviProjection_apply F.Carrier y i a b, hy, glTwist_entry, glTwist_entry,
    revCoord, revCoord, B.reverse.val_index_eq_blockOffset, B.reverse.val_index_eq_blockOffset]
  have h := congrArg (fun m : B.Levi F.Carrier => m i.rev b.rev a.rev)
    ((B.leviProjection F.Carrier).map_inv x)
  have hs (l r s : ℕ) : (-1 : F.Carrier) ^ (l + r) * (-1) ^ (l + s) =
      (-1) ^ r * (-1) ^ s := by
    rw [pow_add, pow_add, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [hs]
  exact congrArg (fun z => (-1 : F.Carrier) ^ a.val * (-1) ^ b.val * c z) h

include hc hcont in
private theorem norm_entrywise (r : ℕ) (g : GeneralLinear r F.Carrier) :
    (T).determinantNorm r (BaseChange.entrywiseAut c r g) = (T).determinantNorm r g := by
  let := (T).topology
  let := (T).valuativeRel
  let := (T).localField
  have hi : Continuous c.toRingEquiv.symm := by
    have he : (c.toRingEquiv.symm : F.Carrier → F.Carrier) = c := by
      funext x
      apply c.injective
      exact (c.apply_symm_apply x).trans
        (congrArg (fun e : F.Carrier ≃ₐ[K] F.Carrier => e x) hc).symm
    rw [he]
    exact hcont
  rw [← Units.val_inj, ← NNReal.coe_inj, (T).determinantNorm_coe, (T).determinantNorm_coe]
  change (T).normalizedAbs ↑(Matrix.GeneralLinearGroup.det
    (Matrix.GeneralLinearGroup.map c.toRingEquiv.toRingHom g)) = (T).normalizedAbs _
  rw [Matrix.GeneralLinearGroup.map_det, ← (T).residueNormalizedAbsoluteValue_eq_normalizedAbs,
    ← (T).residueNormalizedAbsoluteValue_eq_normalizedAbs]
  exact LocalField.residueNormalizedAbsoluteValue_map c.toRingEquiv hcont hi _

include hcont in
private theorem norm_twist (r : ℕ) (g : GeneralLinear r F.Carrier) :
    (T).determinantNorm r (glTwist c r hc g) = ((T).determinantNorm r g)⁻¹ := by
  rw [glTwist_apply, map_mul, map_mul, map_inv, (T).determinantNorm_inverseTranspose,
    norm_entrywise F c hc hcont, mul_comm _ (((T).determinantNorm r g)⁻¹), mul_assoc,
    mul_inv_cancel, mul_one]

include hcont in
private theorem power_twist (r : ℕ) (t : ℂ) (g : GeneralLinear r F.Carrier) :
    (T).determinantComplexPower r (-t) (glTwist c r hc g) = (T).determinantComplexPower r t g := by
  have he : (T).determinantComplexPower r t (glTwist c r hc g) =
      (T).determinantComplexPower r t g⁻¹ := by
    apply Units.ext
    rw [(T).determinantComplexPower_apply, (T).determinantComplexPower_apply,
      norm_twist F c hc hcont, map_inv]
  rw [(T).determinantComplexPower_neg, MonoidHom.inv_apply, he, map_inv, inv_inv]

include hcont in
private theorem half_modulus (x : B.parabolic F.Carrier) (y : B.reverse.parabolic F.Carrier)
    (hy : y.val = glTwist c n hc x.val) :
    (T).parabolicHalfModulus B.reverse y = (T).parabolicHalfModulus B x := by
  let m := B.leviProjection F.Carrier x
  have hm : B.reverse.leviProjection F.Carrier y =
      fun i : Fin B.reverse.length => glTwist c (B.size i.rev) hc (m i.rev) :=
    funext (fun i => projection F c hc B x y hy i)
  rw [(T).parabolicHalfModulus_apply, (T).parabolicHalfModulus_apply, hm,
    (T).leviHalfModulus_reverse B (fun i => glTwist c (B.size i) hc (m i))]
  have he : (T).leviHalfModulus B (fun i => glTwist c (B.size i) hc (m i)) =
      (T).leviHalfModulus B (fun i => inverseTranspose (B.size i) F.Carrier (m i)) := by
    apply Units.ext
    simp only [PadicField.TopologicalData.leviHalfModulus_apply,
      PadicField.TopologicalData.leviModulus_apply, norm_twist F c hc hcont,
      (T).determinantNorm_inverseTranspose]
  rw [he, (T).leviHalfModulus_inverseTranspose, inv_inv]

variable (π : Blocks.{u,v} F.canonicalTopologicalData B) (s : Fin B.length → ℂ)

private theorem tensor_action (x : B.parabolic F.Carrier) (y : B.reverse.parabolic F.Carrier)
    (hy : y.val = glTwist c n hc x.val) (v : BlockTensor.{u,v} (T) B π) :
    (thetaTensor F c hc hcont B π) (blockTensorRepresentation (T) B (twistedBlocks (T) B π s)
        (B.leviProjection F.Carrier x) v) =
      blockTensorRepresentation (T) B.reverse
        (twistedBlocks (T) B.reverse (thetaBlocks F c hc hcont B π) (thetaParameter s))
        (B.reverse.leviProjection F.Carrier y) ((thetaTensor F c hc hcont B π) v) := by
  let := (T).topology
  let A (i : Fin B.length) : Module.End ℂ (π i) :=
    (twistedBlocks (T) B π s i).representation (B.leviProjection F.Carrier x i)
  let D (i : Fin B.length) : Module.End ℂ (π i.rev) :=
    (twistedBlocks (T) B.reverse (thetaBlocks F c hc hcont B π) (thetaParameter s) i).representation
      (B.reverse.leviProjection F.Carrier y i)
  have hD : (fun i : Fin B.length => A i.rev) = D := by
    funext i
    apply LinearMap.ext
    intro w
    let g := B.leviProjection F.Carrier x i.rev
    let h := B.reverse.leviProjection F.Carrier y i
    change ((T).determinantComplexPower (B.size i.rev) (s i.rev) g : ℂ) •
        (π i.rev).representation g w =
      ((T).determinantComplexPower (B.size i.rev) (-s i.rev) h : ℂ) •
        (π i.rev).representation (glTwist c (B.size i.rev) hc h) w
    have he : h = glTwist c (B.size i.rev) hc g := projection F c hc B x y hy i
    rw [he, power_twist F c hc hcont, glTwist_glTwist]
  have h := PiTensorProduct.map_reindex A Fin.revPerm v
  change PiTensorProduct.map (fun i : Fin B.length => A i.rev)
    (PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) Fin.revPerm v) = _ at h
  rw [hD] at h
  exact h.symm

private theorem exists_equiv : Nonempty (PinnedPullback F c hc hcont B π s) := by
  let := (T).topology
  let := NormalizedIntertwining.isTopologicalRing (T)
  let := (T).generalLinearTopologicalGroup n
  let θ := glTwistContinuous c n hc hcont
  let e : B.parabolic F.Carrier ≃ₜ* B.reverse.parabolic F.Carrier :=
    ClosedSemidirect.transportSubgroupEquiv θ (mem_iff F c hc B)
  let J := thetaTensor F c hc hcont B π
  let π' := thetaBlocks F c hc hcont B π
  let σ := blockTensorRepresentation (T) B (twistedBlocks (T) B π s)
  let τ := blockTensorRepresentation (T) B.reverse
    (twistedBlocks (T) B.reverse π' (thetaParameter s))
  let ρ := twist ((T).parabolicHalfModulus B) (σ.comp (B.leviProjection F.Carrier))
  let ρ' := twist ((T).parabolicHalfModulus B.reverse) (τ.comp (B.reverse.leviProjection F.Carrier))
  have hρ (y : B.reverse.parabolic F.Carrier) (w : BlockTensor (T) B.reverse π') :
      ρ (e.symm y) (J.symm w) = J.symm (ρ' y w) := by
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨v, rfl⟩ := J.surjective w
    erw [e.symm_apply_apply, J.symm_apply_apply, J.eq_symm_apply]
    change J (((T).parabolicHalfModulus B x : ℂ) • σ (B.leviProjection F.Carrier x) v) =
      ((T).parabolicHalfModulus B.reverse (e x) : ℂ) •
        τ (B.reverse.leviProjection F.Carrier (e x)) (J v)
    erw [map_smul, half_modulus F c hc hcont B x (e x) rfl]
    exact congrArg (fun w => ((T).parabolicHalfModulus B x : ℂ) • w)
      (tensor_action F c hc hcont B π s x (e x) rfl v)
  refine ⟨⟨Induction.transportSmoothInducedEquiv (σ := ρ) (τ := ρ') θ e.symm.toMulEquiv
    J.symm (fun _ => rfl) hρ, ?_⟩⟩
  intro f g
  rfl

private theorem unique : Subsingleton (PinnedPullback F c hc hcont B π s) := by
  let := (T).topology
  constructor
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have he : a = b := by
    apply Representation.Equiv.ext
    funext f
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact (ha f g).trans (hb f g).symm
  subst b
  rfl

end PinnedPullback

/-- The pinned twist acts on every smooth normalized product by the unique
pullback with the prescribed tensor reindexing. -/
theorem pinnedPullback : PinnedPullbackStatement.{u,v,z} := by
  intro p hp F K hK hA c hc hcont n B π s
  exact ⟨PinnedPullback.exists_equiv F c hc hcont B π s,
    PinnedPullback.unique F c hc hcont B π s⟩

end Langlands.Endoscopy.TwistedGL
