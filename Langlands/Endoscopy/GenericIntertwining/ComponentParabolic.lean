import Langlands.Endoscopy.GenericIntertwining.ComponentInduction
import Langlands.Endoscopy.GenericIntertwining.Models
import Langlands.Representation.Twist.SmoothProof

/-! # Normalized induction from a Levi meeting both components -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Component.Reflection

open Induction
open scoped NNReal

universe g v w

variable {G : Type g} [Group G] {H : Subgroup G} {ε : G} (r : Reflection H ε)

include r in
theorem inside {P : Subgroup G} (he : ε ∈ P) : Reflection (H.subgroupOf P) ⟨ε,he⟩ where
  sq := Subtype.ext r.sq
  outside := r.outside
  coset p hp := r.coset p.val hp

include r in
theorem insideInf {P : Subgroup G} (he : ε ∈ P) :
    Reflection ((P ⊓ H).subgroupOf P) ⟨ε,he⟩ where
  sq := Subtype.ext r.sq
  outside h := r.outside h.2
  coset p hp := ⟨P.mul_mem he p.property, r.coset p.val (fun h => hp ⟨p.property,h⟩)⟩

variable [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]
    {D : Parabolic G} (hN : D.N ≤ H) (he : ε ∈ D.M)
    {π : Representation ℂ D.M V} {σ : Representation ℂ (H.subgroupOf D.M) W}
    (j : σ.IntertwiningMap (π.comp (H.subgroupOf D.M).subtype))

/-- The actual positive half-modulus is trivial on an involution. -/
theorem half_involution (e : D.P) (hs : e * e = 1) : D.half.toMonoidHom e = 1 := by
  let δ := Jacquet.positiveHalfCharacter
    (HaarModulus.closedRestrictCharacter D.N D.closed D.P D.split.le_normalizer)
  have hd : δ e = 1 := by
    apply Units.ext
    apply (mul_self_inj zero_le zero_le).mp
    rw [← Units.val_mul, ← map_mul, hs, map_one, Units.val_one, one_mul]
  change Jacquet.complexCharacter δ e = 1
  unfold Jacquet.complexCharacter
  rw [MonoidHom.comp_apply, hd, map_one]

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
include hN in
theorem projection_mem (p : D.P) (hp : p.val ∈ H) : (D.split.projection p).val ∈ H := by
  have h := H.mul_mem hp (H.inv_mem (hN (D.split.projection_inv_mul_mem p)))
  rwa [mul_inv_rev, mul_inv_cancel_left, inv_inv] at h

/-- Levi projection on the intersection, with codomain the connected Levi. -/
def insideProjection (hN : D.N ≤ H) : ↥(D.P ⊓ H) →* H.subgroupOf D.M where
  toFun p := ⟨D.split.projection ⟨p.val,p.property.1⟩, projection_mem hN _ p.property.2⟩
  map_one' := Subtype.ext (map_one D.split.projection)
  map_mul' p q := Subtype.ext (map_mul D.split.projection
    ⟨p.val,p.property.1⟩ ⟨q.val,q.property.1⟩)

/-- The inflated and normalized action on `P ∩ H`, using the ambient modulus. -/
abbrev coefficient (hN : D.N ≤ H) (σ : Representation ℂ (H.subgroupOf D.M) W) :=
  twist (D.half.toMonoidHom.comp (Subgroup.inclusion (inf_le_left : D.P ⊓ H ≤ D.P)))
    (σ.comp (insideProjection hN))

abbrev fullCoefficient (D : Parabolic G) (π : Representation ℂ D.M V) :=
  twist D.half.toMonoidHom (π.comp D.split.projection)

/-- The component injection on normalized coefficients. -/
def inflate (hN : D.N ≤ H) (j : σ.IntertwiningMap (π.comp (H.subgroupOf D.M).subtype)) :
    Representation.IntertwiningMap
      ((coefficient hN σ).comp (Subgroup.subgroupOfEquivOfLe
        (inf_le_left : D.P ⊓ H ≤ D.P)).toMonoidHom)
      ((fullCoefficient D π).comp ((D.P ⊓ H).subgroupOf D.P).subtype) where
  toLinearMap := j.toLinearMap
  isIntertwining' p := by
    ext x
    let q : ↥(D.P ⊓ H) := ⟨p.val.val,p.property⟩
    change j.toLinearMap ((D.half.toMonoidHom p.val : ℂ) • σ (insideProjection hN q) x) =
      (D.half.toMonoidHom p.val : ℂ) • (π.comp (H.subgroupOf D.M).subtype)
        (insideProjection hN q) (j.toLinearMap x)
    rw [map_smul]
    exact congrArg ((D.half.toMonoidHom p.val : ℂ) • ·) (j.isIntertwining _ _ (insideProjection hN q) x)

variable {j} (hj : Tempered.ConjugatePieces (H.subgroupOf D.M) ⟨ε,he⟩ π σ j)

include r hj in
theorem inflate_pieces (hN : D.N ≤ H) :
    Tempered.ConjugatePieces ((D.P ⊓ H).subgroupOf D.P) ⟨ε,D.split.levi_le he⟩
      (fullCoefficient D π) _ (inflate hN j) := by
  let e : D.P := ⟨ε,D.split.levi_le he⟩
  have h : fullCoefficient D π e = π ⟨ε,he⟩ := by
    change (D.half.toMonoidHom e : ℂ) • π (D.split.projection e) = _
    rw [half_involution e (Subtype.ext r.sq), Units.val_one, one_smul,
      show D.split.projection e = ⟨ε,he⟩ from D.split.projection_levi ⟨ε,he⟩]
  unfold Tempered.ConjugatePieces
  rw [h]
  exact hj

/-- Smoothness on the intersection follows from continuity of the original projection. -/
theorem coefficient_smooth (hN : D.N ≤ H) (hp : Continuous D.split.projection)
    (hs : IsSmooth σ) : IsSmooth (coefficient hN σ) := by
  have hi : Continuous (Subgroup.inclusion (inf_le_left : D.P ⊓ H ≤ D.P)) :=
    continuous_subtype_val.subtype_mk _
  have hc : Continuous (insideProjection hN) := (hp.comp hi).subtype_mk _
  exact (isSmooth_twist_iff (D.half.toMonoidHom.comp
    (Subgroup.inclusion (inf_le_left : D.P ⊓ H ≤ D.P))) _ (D.half.isOpen_ker.preimage hi)).mpr (isSmooth_comp _ hc hs)

variable (ho : IsOpen (H : Set G)) (hp : Continuous D.split.projection) (hs : IsSmooth σ)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem open_inside (ho : IsOpen (H : Set G)) (P : Subgroup G) :
    IsOpen ((P ⊓ H).subgroupOf P : Set P) := by
  have heq : ((P ⊓ H).subgroupOf P : Set P) = Subtype.val ⁻¹' (H : Set G) := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.property,h⟩⟩
  rw [heq]
  exact ho.preimage continuous_subtype_val

/-- The isomorphism of the two full induced representations in Lemma 2.1.3(b),
when the Levi restriction has two conjugate summands. -/
def parabolicEquiv (r : Reflection H ε) (ho : IsOpen (H : Set G)) (hN : D.N ≤ H)
    (hp : Continuous D.split.projection) (he : ε ∈ D.M) (hs : IsSmooth σ)
    (hj : Tempered.ConjugatePieces (H.subgroupOf D.M) ⟨ε,he⟩ π σ j) :
    (smoothInduced (D.P ⊓ H) (coefficient hN σ)).Equiv (D.ind π) := by
  have hc : Continuous (Subgroup.subgroupOfEquivOfLe (inf_le_left : D.P ⊓ H ≤ D.P)).toMonoidHom :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact flatten inf_le_left (r.insideInf (D.split.levi_le he)) (open_inside ho D.P)
    (coefficient hN σ) (isSmooth_comp _ hc (coefficient_smooth hN hp hs))
    (r.inflate_pieces he hj hN)

/-- The actual connected induced model, with the ambient twist carried along. -/
abbrev connected (hN : D.N ≤ H) (σ : Representation ℂ (H.subgroupOf D.M) W) :=
  inner inf_le_right (coefficient hN σ)

include r ho hp hs hj in
theorem parabolic_pieces (hN : D.N ≤ H) :
    ∃ i : (connected hN σ).IntertwiningMap ((D.ind π).comp H.subtype),
      Tempered.ConjugatePieces H ε (D.ind π) (connected hN σ) i := by
  let e := (smoothStagesEquiv _ H inf_le_right (coefficient hN σ)).trans
    (r.parabolicEquiv ho hN hp he hs hj)
  exact ⟨_, r.through_pieces ho (smoothInduced_smooth _ _) e⟩

include r ho hp hs hj in
theorem parabolic_finrank {U : Subgroup G} {χ : U →* ℂˣ} (hU : U ≤ H)
    (hc : Outer.Preserves ε U χ) (hN : D.N ≤ H)
    [Module.Finite ℂ (componentSpace hU χ (connected hN σ))] :
    Module.finrank ℂ (Whittaker.functionals U χ (D.ind π)) =
      2 * Module.finrank ℂ (componentSpace hU χ (connected hN σ)) := by
  obtain ⟨i, hi⟩ := r.parabolic_pieces he hj ho hp hs hN
  exact Component.finrank hU hc hi r.sq

end Langlands.Endoscopy.GenericIntertwining.Component.Reflection
