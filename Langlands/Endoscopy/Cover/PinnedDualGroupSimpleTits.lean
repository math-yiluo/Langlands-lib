import Langlands.Endoscopy.Cover.PinnedDualGroupChange
import Langlands.GroupScheme.Rational.LinkedRootOppositePairs
import Langlands.GroupScheme.Rational.RootSubgroupConjugation

/-! # Existence of the dual simple Tits elements of a pinned dual group

The matrix of the pinned lift `n_a = y(-1) x_a(1) y(-1)` of a simple reflection is a dual Tits
element `x_a(1) u(-1) x_a(1)` in the sense of `TransferFactor.IsDualSimpleTitsElement`, where
`u(c) = n_a⁻¹ x_a(-c) n_a` is a root homomorphism of the negative simple coroot.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

universe u v w

namespace Langlands.GroupScheme

namespace SplitPinning

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local instance pinnedDualSimpleTitsMono : Mono p.inclusion.hom.hom.left :=
  p.isMaximalTorus.2.1.mono

namespace NormalizedRootParametrization

open LocalSplitCell RankOneRootCellRelation

variable {p} {a : p.base.support} (x : p.NormalizedRootParametrization a)

/-- The negative partner of `x` is nontrivial at a nonzero scalar. -/
theorem negPoint_ne_one {c : k} (hc : c ≠ 0) : x.negPoint c ≠ 1 := by
  intro h
  have : Mono x.linked.negative.hom.hom := x.linked.negative_represents.1
  have h0 : x.linked.xmPoint 0 = 1 := (x.linked.pinnedData).xm_zero
  change x.linked.xmPoint c = 1 at h
  rw [← h0] at h
  have h' := (cancel_mono x.linked.negative.hom.hom).mp h
  have h'' := gpt_injective h'
  exact hc ((LinkedRootParametrization.secMap k).injective h'')

end NormalizedRootParametrization

/-- The pinned lift of the simple reflection `s_a` is `y(-1) x_a(1) y(-1)`, where `y` is the
negative partner of the normalized simple root map `x_a`. -/
theorem titsNormalizerPoint_eq_negPoint (a : p.base.support) :
    (p.titsNormalizerPoint a : rationalPoints G) =
      (p.normalizedSimpleRootParametrizations a).negPoint (-1) *
        (p.normalizedSimpleRootParametrizations a).unitPoint *
        (p.normalizedSimpleRootParametrizations a).negPoint (-1) := by
  let x := p.normalizedSimpleRootParametrizations a
  change x.reflectionRepresentative.point = _
  rw [x.reflectionRepresentative_point,
    ← x.eq_oppositeFactorPair x.isOppositeFactorPair_unitPoint]

/-- Conjugation by the inverse of the pinned lift `n_a` carries `x_a(1)` to `y(-1)`. -/
theorem titsNormalizerPoint_inv_conj_unitPoint (a : p.base.support) :
    (p.titsNormalizerPoint a : rationalPoints G)⁻¹ *
        (p.normalizedSimpleRootParametrizations a).unitPoint *
        (p.titsNormalizerPoint a : rationalPoints G) =
      (p.normalizedSimpleRootParametrizations a).negPoint (-1) := by
  set x := p.normalizedSimpleRootParametrizations a with hxdef
  set n := p.titsNormalizerPoint a with hndef
  set y := x.negPoint (-1) with hydef
  have hn : (n : rationalPoints G) = y * x.unitPoint * y := p.titsNormalizerPoint_eq_negPoint a
  have hact : weylAction p.inclusion n (p.rootDatum.root a) = -p.rootDatum.root a := by
    rw [p.weylAction_titsNormalizerPoint a]
    exact p.rootDatum.reflection_apply_self a
  have hinv : weylAction p.inclusion n⁻¹ (-p.rootDatum.root a) = p.rootDatum.root a := by
    rw [← hact, map_inv]
    exact (weylAction p.inclusion n).symm_apply_apply _
  have hinv' : weylAction p.inclusion n⁻¹ (p.rootDatum.root a) = -p.rootDatum.root a := by
    have h := congrArg (fun z => -z) hinv
    simpa only [map_neg, neg_neg] using h
  have hy : y ∈ (RelativeRoot.subgroup p.inclusion (-p.rootDatum.root a)).carrier
      (Over.mk (𝟙 _)) := x.negPoint_mem (-1)
  have hv : (n : rationalPoints G)⁻¹ * y * n ∈
      (RelativeRoot.subgroup p.inclusion (p.rootDatum.root a)).carrier (Over.mk (𝟙 _)) := by
    have h := RelativeRoot.normalizer_conj_mem p.inclusion (-p.rootDatum.root a) n⁻¹ hy
    simpa only [G.constantPoint_self, Subgroup.coe_inv, inv_inv, hinv] using h
  have hu : (n : rationalPoints G)⁻¹ * x.unitPoint * n ∈
      (RelativeRoot.subgroup p.inclusion (-p.rootDatum.root a)).carrier (Over.mk (𝟙 _)) := by
    have h := RelativeRoot.normalizer_conj_mem p.inclusion (p.rootDatum.root a) n⁻¹
      x.unitPoint_mem
    simpa only [G.constantPoint_self, Subgroup.coe_inv, inv_inv, hinv'] using h
  have hv1 : (n : rationalPoints G)⁻¹ * y * n ≠ 1 := by
    intro h
    apply x.negPoint_ne_one (c := -1) (neg_ne_zero.mpr one_ne_zero)
    calc y = (n : rationalPoints G) * ((n : rationalPoints G)⁻¹ * y * n) *
          (n : rationalPoints G)⁻¹ := by group
      _ = 1 := by rw [h]; group
  obtain ⟨c, hc⟩ := x.linked.exists_xpPoint_eq hv
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hv1
    rw [← hc]
    exact (x.linked.pinnedData).xp_zero
  rw [x.xpPoint_linked] at hc
  have e : y * ((n : rationalPoints G)⁻¹ * y * n) * ((n : rationalPoints G)⁻¹ * x.unitPoint * n) =
      n := by
    rw [hn]
    group
  have hq : RelativeRoot.IsOppositeFactorPair p.inclusion (p.rootDatum.root a)
      (x.toRootParametrization.rationalPoint ((Units.mk0 c hc0 : kˣ) : k))
      (y, (n : rationalPoints G)⁻¹ * x.unitPoint * n) := by
    refine ⟨hy, hu, ?_⟩
    change y * x.toRootParametrization.rationalPoint ((Units.mk0 c hc0 : kˣ) : k) *
      ((n : rationalPoints G)⁻¹ * x.unitPoint * n) ∈ normalizerPoints p.inclusion
    rw [Units.val_mk0, hc, e]
    exact n.2
  have h := x.eq_negPoint_of_isOppositeFactorPair (Units.mk0 c hc0) hq
  exact (congrArg Prod.snd h).trans (congrArg Prod.fst h).symm

end SplitPinning

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme LocalDuality TransferFactor Parameter Generic

/-- If conjugating `x` by `m⁻¹` gives `y` and `m = y x y`, then also `m = x y x`. -/
theorem eq_mul_mul_of_inv_conj {H : Type*} [Group H] {m x y : H} (h1 : m⁻¹ * x * m = y)
    (h2 : m = y * x * y) : m = x * y * x := by
  have h3 : y * x * y * y = x * (y * x * y) := by
    rw [← h2, ← h1]
    group
  have h4 : y * x * y * y = x * y * x * y := by
    rw [h3]
    group
  rw [h2]
  exact mul_right_cancel h4

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

namespace PinnedDualGroup

variable (D : PinnedDualGroup P b L)

local instance pinnedDualSimpleTitsMono' : Mono D.pinning.inclusion.hom.hom.left :=
  D.pinning.isMaximalTorus.2.1.mono

/-- The simple root of the pinning matched with a simple index `i` of `b`. -/
def simpleIndex {i : I} (hi : i ∈ b.support) : D.pinning.base.support :=
  ⟨_, D.mem_pinning_base hi⟩

/-- The pinned lift in the dual group of the simple reflection matched with `i`. -/
def titsPoint {i : I} (hi : i ∈ b.support) : rationalPoints D.group :=
  D.pinning.titsNormalizerPoint (D.simpleIndex hi)

/-- The `i`-th simple root homomorphism at `1` is the matrix of the unit point of the normalized
root map. -/
theorem rootEmbedding_one {i : I} (hi : i ∈ b.support) :
    D.rootEmbedding i (ofAdd 1) =
      D.matrix (D.pinning.normalizedSimpleRootParametrizations (D.simpleIndex hi)).unitPoint := by
  rw [D.rootEmbedding_of_mem hi]
  rfl

/-- The pinned lift acts on the dual torus by the simple coreflection of `i`. -/
theorem titsPoint_conj_torusEmbedding {i : I} (hi : i ∈ b.support) (t : SplitDual F K T) :
    D.matrix (D.titsPoint hi) * D.torusEmbedding t * (D.matrix (D.titsPoint hi))⁻¹ =
      D.torusEmbedding
        (t.comp (P.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative) := by
  set a := D.simpleIndex hi with hadef
  set n := D.pinning.titsNormalizerPoint a with hndef
  set σ := normalizingAut D.pinning.inclusion n with hσdef
  have hσ : IsNormalizingPoint D.pinning.inclusion n σ :=
    isNormalizingPoint_normalizingAut D.pinning.inclusion n
  have hconj : (n : rationalPoints D.group) *
      rationalPoints.map D.pinning.inclusion (D.torusPoint t) * (n : rationalPoints D.group)⁻¹ =
      rationalPoints.map D.pinning.inclusion
        (rationalPoints.map (CommGroupScheme.groupHom σ.hom) (D.torusPoint t)) := by
    have h := congrArg (fun f : D.pinning.torus.toGrp ⟶ D.group => D.torusPoint t ≫ f.hom.hom) hσ
    simp only [Grp.comp_hom_hom, ← Category.assoc] at h
    rw [comp_innerIso_hom] at h
    simpa only [rationalPoints.map_apply, D.group.constantPoint_self] using h
  have hia : D.datum.indexEquiv a = i := Equiv.apply_symm_apply _ _
  have hchar : rationalPoints.map (CommGroupScheme.groupHom σ.hom) (D.torusPoint t) =
      D.torusPoint (t.comp (P.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative) := by
    apply D.pinning.isSplitTorus.eq_of_characterValues_eq
    intro χ
    rw [characterValues_map_groupHom, D.characterValues_torusPoint,
      D.characterValues_torusPoint]
    have h1 : weylAction D.pinning.inclusion n (σ.hom ≫ χ) = χ := by
      change σ.inv ≫ σ.hom ≫ χ = χ
      rw [Iso.inv_hom_id_assoc]
    rw [D.pinning.weylAction_titsNormalizerPoint a] at h1
    have hrefl : σ.hom ≫ χ = D.pinning.rootDatum.reflection a χ := by
      calc σ.hom ≫ χ = D.pinning.rootDatum.reflection a
            (D.pinning.rootDatum.reflection a (σ.hom ≫ χ)) :=
          (D.pinning.rootDatum.reflection_same a _).symm
        _ = D.pinning.rootDatum.reflection a χ := by rw [h1]
    have hw := D.datum.weightEquiv_reflection a χ
    rw [RootPairing.Equiv.weightEquiv_apply, RootPairing.Equiv.weightEquiv_apply, hia] at hw
    rw [hrefl, hw]
    rfl
  change D.matrix (D.titsPoint hi) * D.matrix (rationalPoints.map D.pinning.inclusion
      (D.torusPoint t)) * (D.matrix (D.titsPoint hi))⁻¹ =
    D.matrix (rationalPoints.map D.pinning.inclusion (D.torusPoint
      (t.comp (P.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative)))
  rw [← map_inv, ← map_mul, ← map_mul, ← hchar, ← hconj]
  rfl

/-- The negative root homomorphism `u(c) = n⁻¹ x_i(-c) n` attached to the pinned lift `n`. -/
def negRootEmbedding {i : I} (hi : i ∈ b.support) : Multiplicative ℂ →* ComplexGL L.n :=
  (MulAut.conj (D.matrix (D.titsPoint hi))⁻¹).toMonoidHom.comp
    ((D.rootEmbedding i).comp invMonoidHom)

theorem negRootEmbedding_apply {i : I} (hi : i ∈ b.support) (c : Multiplicative ℂ) :
    D.negRootEmbedding hi c =
      (D.matrix (D.titsPoint hi))⁻¹ * D.rootEmbedding i c⁻¹ * D.matrix (D.titsPoint hi) := by
  simp only [negRootEmbedding, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    invMonoidHom_apply, inv_inv]

/-- `u` is a root homomorphism of the negative simple coroot `-α_i^∨` for `j(T̂)`. -/
theorem isDualRootHom_negRootEmbedding {i : I} (hi : i ∈ b.support) :
    IsDualRootHom L.group D.torusEmbedding (-P.coroot i) (D.negRootEmbedding hi) := by
  refine ⟨fun c => ?_, fun t c => ?_⟩
  · rw [D.negRootEmbedding_apply hi, D.rootEmbedding_of_mem hi, MonoidHom.comp_apply, ← map_inv,
      ← map_mul, ← map_mul]
    exact D.matrix_mem_group _
  · set m := D.matrix (D.titsPoint hi) with hm
    set t' := t.comp (P.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative with ht'
    have hconj : D.torusEmbedding t = m⁻¹ * D.torusEmbedding t' * m := by
      rw [ht', ← D.titsPoint_conj_torusEmbedding hi t, ← hm]
      group
    have hroot := (D.isDualRootHom hi).2 t' c⁻¹
    have hval : (t' (ofAdd (P.coroot i)) : ℂ) = (t (ofAdd (-P.coroot i)) : ℂ) := by
      change (t (ofAdd (P.coreflection i (P.coroot i))) : ℂ) = _
      rw [RootPairing.coreflection_apply_self]
    rw [D.negRootEmbedding_apply hi, D.negRootEmbedding_apply hi, ← hm, hconj]
    have e : m⁻¹ * D.torusEmbedding t' * m * (m⁻¹ * D.rootEmbedding i c⁻¹ * m) *
        (m⁻¹ * D.torusEmbedding t' * m)⁻¹ =
        m⁻¹ * (D.torusEmbedding t' * D.rootEmbedding i c⁻¹ * (D.torusEmbedding t')⁻¹) * m := by
      group
    rw [e, hroot, hval, toAdd_inv, mul_neg, ofAdd_neg]

/-- The matrix of the pinned lift is the dual Tits element of the simple coroot `α_i^∨`. -/
theorem isDualSimpleTitsElement_titsPoint {i : I} (hi : i ∈ b.support) :
    IsDualSimpleTitsElement L.group P D.torusEmbedding D.rootEmbedding i
      (D.matrix (D.titsPoint hi)) := by
  refine ⟨D.negRootEmbedding hi, D.isDualRootHom_negRootEmbedding hi, ?_,
    D.titsPoint_conj_torusEmbedding hi⟩
  have h1 := D.pinning.titsNormalizerPoint_inv_conj_unitPoint (D.simpleIndex hi)
  have h2 := D.pinning.titsNormalizerPoint_eq_negPoint (D.simpleIndex hi)
  have h1' := congrArg D.matrix h1
  have h2' := congrArg D.matrix h2
  simp only [map_mul, map_inv] at h1' h2'
  rw [D.negRootEmbedding_apply hi, ofAdd_neg, inv_inv, D.rootEmbedding_one hi]
  change D.matrix (D.titsPoint hi) = _
  have h1'' : (D.matrix (D.titsPoint hi))⁻¹ *
      D.matrix (D.pinning.normalizedSimpleRootParametrizations (D.simpleIndex hi)).unitPoint *
      D.matrix (D.titsPoint hi) = D.matrix
        ((D.pinning.normalizedSimpleRootParametrizations (D.simpleIndex hi)).negPoint (-1)) := h1'
  rw [h1'']
  exact eq_mul_mul_of_inv_conj h1'' h2'

end PinnedDualGroup

/-- Every simple coroot of a pinned dual group has a dual Tits element. -/
theorem PinnedDualGroup.simpleTitsExists : PinnedDualGroup.SimpleTitsExistsStatement.{u, v, w} := by
  intro F K _ _ _ T I P b W _ L D i hi
  exact ⟨_, D.isDualSimpleTitsElement_titsPoint hi⟩

end Langlands.Endoscopy.Cover
