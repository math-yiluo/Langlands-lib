import Langlands.Ngo.CameralCharacterValues
import Langlands.Ngo.CameralComparison

/-! # Weyl equivariance of the character values of the toral part

A point `n` of `G` normalizing the maximal torus through an automorphism `σ` transports toral
tangent vectors, conjugators to the Kostant section and toral parts: if `t` is a toral part of
`a` at a point `x` of the toral cover and `σ` acts on characters through the Weyl element `w`,
then `σ⁻¹(t)` is a toral part of `a` at `x ∘ w`. Applied to the localization of `B ⊗[R] O`, the
character values of the toral part are equivariant for the Weyl group acting on characters and
on the first factor of `B ⊗[R] O`. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.Ngo

namespace CameralValues

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}

set_option hygiene false in
local notation "𝔅" => toralAlgebra k (characterLattice p.torus)
set_option hygiene false in
local notation "ℜ" => toralInvariants k p.rootDatum

attribute [local instance] smulCommClass_toralInvariants

section Transport

variable {A : Type u} [CommRing A] [Algebra k A]

/-- The `A`-point of `G` given by a point over the base. -/
abbrev basePointAt (n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) (A : Type u) [CommRing A]
    [Algebra k A] : Lie.AffinePoints G A :=
  G.constantPoint n _

omit [IsAffineHom G.X.hom] in
/-- An automorphism `σ` of a torus transports toral tangent vectors: the coordinates of
`σ(ξ)` are those of `ξ` composed with the action of `σ` on characters. -/
theorem isToralTangent_aut {T : CommGroupScheme (Spec (CommRingCat.of k))} (σ : T ≅ T)
    {ξ : lieKernel T.toGrp A} {x : toralAlgebra k (characterLattice T) →ₐ[k] A}
    (hx : IsToralTangent ξ x) :
    IsToralTangent (Lie.targetMap (CommGroupScheme.groupHom σ.hom) A ξ)
      (x.comp (toralMap k (characterAut σ).symm.toLinearMap)) := by
  intro y
  rw [AlgHom.comp_apply, toralMap_linear, hx]
  change (Lie.characterValue (σ.hom ≫ y) ξ.val : DualNumber A).snd = _
  rw [Lie.characterValue_comp]
  rfl

/-- A normalizing point acts on toral vectors through its automorphism of the torus. -/
theorem toralVector_targetMap {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X}
    {σ : p.torus ≅ p.torus} (hn : IsNormalizingPoint p.inclusion n σ)
    (ξ : lieKernel p.torus.toGrp A) :
    toralVector p (Lie.targetMap (CommGroupScheme.groupHom σ.hom) A ξ) =
      G.adjoint A (basePointAt n A) (toralVector p ξ) := by
  apply Additive.toMul.injective
  change Lie.targetMap p.inclusion A (Lie.targetMap (CommGroupScheme.groupHom σ.hom) A ξ) =
    lieKernelConjugation G (basePointAt n A) (Lie.targetMap p.inclusion A ξ)
  apply Subtype.ext
  change (ξ.val ≫ (CommGroupScheme.groupHom σ.hom).hom.hom) ≫ p.inclusion.hom.hom =
    Lie.constant G (basePointAt n A) * (ξ.val ≫ p.inclusion.hom.hom) *
      (Lie.constant G (basePointAt n A))⁻¹
  have hc : Lie.constant G (basePointAt n A) = G.constantPoint n _ :=
    G.constantPoint_naturality n _
  rw [hc, ← comp_innerIso_hom, Category.assoc, Category.assoc]
  exact congrArg (fun i => ξ.val ≫ i.hom.hom) hn.symm

/-- Conjugating a point of the torus by the inverse of a normalizing point applies the inverse
of its automorphism. -/
theorem comp_inv_inclusion {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X}
    {σ : p.torus ≅ p.torus} (hn : IsNormalizingPoint p.inclusion n σ)
    (t : Lie.AffinePoints p.torus.toGrp A) :
    (t ≫ (CommGroupScheme.groupHom σ.inv).hom.hom) ≫ p.inclusion.hom.hom =
      (basePointAt n A)⁻¹ * (t ≫ p.inclusion.hom.hom) * basePointAt n A := by
  have h := congrArg (fun i => t ≫ i.hom.hom) hn.inv
  change (t ≫ p.inclusion.hom.hom) ≫ (G.innerIso n⁻¹).hom.hom.hom =
    (t ≫ (CommGroupScheme.groupHom σ.inv).hom.hom) ≫ p.inclusion.hom.hom at h
  rw [comp_innerIso_hom, constantPoint_inv, inv_inv] at h
  exact h.symm

/-- The character values of `σ⁻¹(t)` are the values of `t` at the transported characters. -/
theorem value_comp_inv {σ : p.torus ≅ p.torus} (t : Lie.AffinePoints p.torus.toGrp A)
    (lam : characterLattice p.torus) :
    SplitCharacterPoint.value lam (t ≫ (CommGroupScheme.groupHom σ.inv).hom.hom) =
      SplitCharacterPoint.value (characterAut σ lam) t := by
  unfold SplitCharacterPoint.value
  rw [Category.assoc]
  rfl

/-- **Weyl transport of toral parts.** If `n` normalizes the torus through `σ`, and `σ` acts on
characters as the Weyl element `w`, then `σ⁻¹(t)` is a toral part of `a` at `x ∘ w` whenever `t`
is a toral part of `a` at `x`. -/
theorem IsToralPart.weyl {x : 𝔅 →ₐ[k] A} {a : Lie.AffinePoints G A}
    {t : Lie.AffinePoints p.torus.toGrp A} (h : IsToralPart p ε x a t)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X} {σ : p.torus ≅ p.torus}
    (hn : IsNormalizingPoint p.inclusion n σ) (w : p.rootDatum.weylGroup)
    (hw : characterAut σ = w.val.weightEquiv) :
    IsToralPart p ε (x.comp (toralAction k p.rootDatum w)) a
      (t ≫ (CommGroupScheme.groupHom σ.inv).hom.hom) := by
  intro A' _ _ f g' hg'
  obtain ⟨ξ', hξ', hg''⟩ := hg'
  have hxw : (f.comp (x.comp (toralAction k p.rootDatum w))).comp
      (toralMap k (characterAut σ).symm.toLinearMap) = f.comp x := by
    apply toralAlgHom_ext k
    intro y
    have hy : w • (characterAut σ).symm y = y := by
      change w.val.weightEquiv ((characterAut σ).symm y) = y
      rw [← hw]
      exact (characterAut σ).apply_symm_apply y
    rw [AlgHom.comp_apply, toralMap_linear, AlgHom.comp_apply, AlgHom.comp_apply,
      toralAction_linear]
    exact congrArg (fun z => f (x (toralLinear k z))) hy
  have hξ : IsToralTangent (Lie.targetMap (CommGroupScheme.groupHom σ.hom) A' ξ') (f.comp x) := by
    rw [← hxw]
    exact isToralTangent_aut σ hξ'
  have hR : (f.comp (x.comp (toralAction k p.rootDatum w))).comp (toralInvariants k p.rootDatum).val =
      (f.comp x).comp (toralInvariants k p.rootDatum).val :=
    AlgHom.ext fun r => congrArg (fun z => f (x z)) (r.property w)
  have hsec : sectionValue p ε (f.comp (x.comp (toralAction k p.rootDatum w))) =
      sectionValue p ε (f.comp x) := by
    change (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
        ((f.comp (x.comp (toralAction k p.rootDatum w))).comp
          (toralInvariants k p.rootDatum).val)).op ≫ ε =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
        ((f.comp x).comp (toralInvariants k p.rootDatum).val)).op ≫ ε
    rw [hR]
  have hadj : G.adjoint A' (g' * (basePointAt n A')⁻¹)
      (toralVector p (Lie.targetMap (CommGroupScheme.groupHom σ.hom) A' ξ')) =
      G.adjoint A' g' (toralVector p ξ') := by
    rw [toralVector_targetMap hn, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
  have hconj : IsSectionConjugator p ε (f.comp x) (g' * (basePointAt n A')⁻¹) :=
    ⟨_, hξ, by rw [hadj, hg'', hsec]⟩
  rw [h A' f _ hconj]
  have e : Lie.affineMap p.torus.toGrp f (t ≫ (CommGroupScheme.groupHom σ.inv).hom.hom) =
      Lie.affineMap p.torus.toGrp f t ≫ (CommGroupScheme.groupHom σ.inv).hom.hom := by
    rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]
  rw [e, comp_inv_inclusion hn]
  group

end Transport

section Equivariance

variable {O : Type u} [CommRing O] [Algebra k O] [Algebra ℜ O] [IsScalarTower k ℜ O]
  {b : SchemeAction G (Lie.vectorScheme G)} {a : Lie.AffinePoints G O}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}

variable (O) in
/-- The Weyl action on the first factor of `B ⊗[R] O`. -/
abbrev weylMap (w : p.rootDatum.weylGroup) : 𝔅 ⊗[ℜ] O →ₐ[ℜ] 𝔅 ⊗[ℜ] O :=
  Algebra.TensorProduct.map (toralInvariantAction k p.rootDatum w) (AlgHom.id ℜ O)

variable (O) in
/-- The Weyl action on the first factor of `B ⊗[R] O`, followed by the localization map. -/
abbrev weylCoverMap (w : p.rootDatum.weylGroup) : 𝔅 ⊗[ℜ] O →ₐ[k] Cover p O :=
  (coverMap p O).comp ((weylMap O w).restrictScalars k)

omit [Algebra k O] [IsScalarTower k ℜ O] in
theorem weylCoverMap_apply (w : p.rootDatum.weylGroup) (z : 𝔅 ⊗[ℜ] O) :
    weylCoverMap O w z = algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (weylMap O w z) :=
  rfl

omit [Algebra k O] [IsScalarTower k ℜ O] in
theorem weylCoverMap_disc (w : p.rootDatum.weylGroup) :
    weylCoverMap O w (disc p O) = algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (disc p O) := by
  have hd : toralAction k p.rootDatum w (rootDiscriminant k p.rootDatum).val =
      (rootDiscriminant k p.rootDatum).val := (rootDiscriminant k p.rootDatum).property w
  change algebraMap (𝔅 ⊗[ℜ] O) (Cover p O)
      (toralAction k p.rootDatum w (rootDiscriminant k p.rootDatum).val ⊗ₜ[ℜ] (1 : O)) = _
  rw [hd]
  rfl

omit [Algebra k O] [IsScalarTower k ℜ O] in
theorem isUnit_weylCoverMap_disc (w : p.rootDatum.weylGroup) :
    IsUnit (weylCoverMap O w (disc p O)) := by
  rw [weylCoverMap_disc]
  exact isUnit_coverPoint p O

omit [Algebra k O] [IsScalarTower k ℜ O] in
theorem weylCoverMap_comp_left (w : p.rootDatum.weylGroup) :
    (weylCoverMap O w).comp (left p O) = (coverPoint p O).comp (toralAction k p.rootDatum w) :=
  AlgHom.ext fun _ => rfl

theorem weylCoverMap_comp_right (w : p.rootDatum.weylGroup) :
    (weylCoverMap O w).comp (right p O) = (coverMap p O).comp (right p O) := by
  apply AlgHom.ext
  intro o
  change algebraMap (𝔅 ⊗[ℜ] O) (Cover p O)
      (toralInvariantAction k p.rootDatum w 1 ⊗ₜ[ℜ] o) =
    algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (1 ⊗ₜ[ℜ] o)
  rw [map_one]

theorem coverValues_ofAdd (lam : characterLattice p.torus) :
    (coverValues p ε O a (.ofAdd lam) : Cover p O) =
      SplitCharacterPoint.value lam (toralPart p ε O a) := by
  rw [coverValues, SplitCharacterPoint.valueHom_apply, toAdd_ofAdd]

/-- The transported toral part is a toral part at the Weyl-twisted point of the localization. -/
theorem isToralPart_weylCoverMap (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (ha : b.act a (baseValue p ε O) = baseValue p ε O)
    {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X} {σ : p.torus ≅ p.torus}
    (hn : IsNormalizingPoint p.inclusion n σ) (w : p.rootDatum.weylGroup)
    (hw : characterAut σ = w.val.weightEquiv) :
    IsToralPart p ε ((weylCoverMap O w).comp (left p O))
      (Lie.affineMap G ((weylCoverMap O w).comp (right p O)) a)
      (toralPart p ε O a ≫ (CommGroupScheme.groupHom σ.inv).hom.hom) := by
  have h0 : IsToralPart p ε (coverPoint p O) (coverElement p O a) (toralPart p ε O a) :=
    isToralPart_toralPart hc hb hχ hε ha
  have ht : IsToralPart p ε ((coverPoint p O).comp (toralAction k p.rootDatum w))
      (coverElement p O a) (toralPart p ε O a ≫ (CommGroupScheme.groupHom σ.inv).hom.hom) :=
    IsToralPart.weyl (A := Cover p O) (x := coverPoint p O) (a := coverElement p O a)
      (t := toralPart p ε O a) h0 hn w hw
  rw [weylCoverMap_comp_left, weylCoverMap_comp_right]
  exact ht

/-- **Equivariance for a Weyl element with a normalizing representative.** -/
theorem values_weyl_of_normalizing [Module.Flat ℜ O] (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (ha : b.act a (baseValue p ε O) = baseValue p ε O)
    {v : Multiplicative (characterLattice p.torus) →* (𝔅 ⊗[ℜ] O)ˣ}
    (hv : ∀ lam, algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (v lam : 𝔅 ⊗[ℜ] O) =
      (coverValues p ε O a lam : Cover p O))
    {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X} {σ : p.torus ≅ p.torus}
    (hn : IsNormalizingPoint p.inclusion n σ) (w : p.rootDatum.weylGroup)
    (hw : characterAut σ = w.val.weightEquiv) (lam : characterLattice p.torus) :
    (v (.ofAdd (w • lam)) : 𝔅 ⊗[ℜ] O) = weylMap O w (v (.ofAdd lam)) := by
  apply algebraMap_cover_injective p hc
  have e1 : (SplitCharacterPoint.value lam
      (toralPart p ε O a ≫ (CommGroupScheme.groupHom σ.inv).hom.hom) : Cover p O) =
      weylCoverMap O w (v (.ofAdd lam)) :=
    value_eq_of_algebraMap hc hb hχ hε ha (hv (.ofAdd lam)) (weylCoverMap O w)
      (isUnit_weylCoverMap_disc w) (isToralPart_weylCoverMap hc hb hχ hε ha hn w hw)
  have e3 : SplitCharacterPoint.value (w • lam) (toralPart p ε O a) =
      SplitCharacterPoint.value lam
        (toralPart p ε O a ≫ (CommGroupScheme.groupHom σ.inv).hom.hom) := by
    rw [value_comp_inv, hw]
    rfl
  exact (hv _).trans ((coverValues_ofAdd (w • lam)).trans
    ((congrArg Units.val e3).trans (e1.trans (weylCoverMap_apply w _))))

/-- **Weyl equivariance of the values.** -/
theorem values_weyl [Module.Flat ℜ O] (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (ha : b.act a (baseValue p ε O) = baseValue p ε O)
    {v : Multiplicative (characterLattice p.torus) →* (𝔅 ⊗[ℜ] O)ˣ}
    (hv : ∀ lam, algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (v lam : 𝔅 ⊗[ℜ] O) =
      (coverValues p ε O a lam : Cover p O))
    (w : p.rootDatum.weylGroup) (lam : characterLattice p.torus) :
    (v (.ofAdd (w • lam)) : 𝔅 ⊗[ℜ] O) = weylMap O w (v (.ofAdd lam)) := by
  obtain ⟨w, hw⟩ := w
  revert lam
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    intro lam
    obtain ⟨n, σ, hn, hσ⟩ := p.isRootDatum.2.2 i
    exact values_weyl_of_normalizing hc hb hχ hε ha hv hn (RootPairing.weylGroup.ofIdx p.rootDatum i)
      (hσ.trans (RootPairing.Equiv.reflection_weightEquiv p.rootDatum i).symm) lam
  | one =>
    intro lam
    have h1 : weylMap O (1 : p.rootDatum.weylGroup) = AlgHom.id ℜ _ := by
      show Algebra.TensorProduct.map (toralInvariantAction k p.rootDatum 1) (AlgHom.id ℜ O) = _
      rw [map_one]
      exact Algebra.TensorProduct.map_id
    have hs : (1 : p.rootDatum.weylGroup) • lam = lam := one_smul _ lam
    exact (congrArg (fun z => (v (.ofAdd z) : 𝔅 ⊗[ℜ] O)) hs).trans
      (AlgHom.congr_fun h1 _).symm
  | mul x y hx hy ihx ihy =>
    intro lam
    have hm : weylMap O (⟨x, hx⟩ * ⟨y, hy⟩ : p.rootDatum.weylGroup) =
        (weylMap O ⟨x, hx⟩).comp (weylMap O ⟨y, hy⟩) := by
      show Algebra.TensorProduct.map (toralInvariantAction k p.rootDatum (⟨x, hx⟩ * ⟨y, hy⟩))
          (AlgHom.id ℜ O) =
        (Algebra.TensorProduct.map (toralInvariantAction k p.rootDatum ⟨x, hx⟩) (AlgHom.id ℜ O)).comp
          (Algebra.TensorProduct.map (toralInvariantAction k p.rootDatum ⟨y, hy⟩) (AlgHom.id ℜ O))
      rw [map_mul, ← Algebra.TensorProduct.map_comp]
      rfl
    have hs : (⟨x * y, mul_mem hx hy⟩ : p.rootDatum.weylGroup) • lam =
        (⟨x, hx⟩ : p.rootDatum.weylGroup) • (⟨y, hy⟩ : p.rootDatum.weylGroup) • lam :=
      mul_smul (⟨x, hx⟩ : p.rootDatum.weylGroup) ⟨y, hy⟩ lam
    exact (congrArg (fun z => (v (.ofAdd z) : 𝔅 ⊗[ℜ] O)) hs).trans
      ((ihx _).trans ((congrArg (weylMap O ⟨x, hx⟩) (ihy lam)).trans
        (AlgHom.congr_fun hm _).symm))

end Equivariance

end CameralValues

end Langlands.Ngo
