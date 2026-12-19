import Langlands.Endoscopy.TwistedGL.PinnedValueStatement
import Langlands.Endoscopy.TwistedGL.PinnedPullbackProof
import Langlands.Endoscopy.TwistedGL.PinnedMeasureStatement
import Langlands.Endoscopy.TwistedGL.PinnedFactorsStatement
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentWeakIntegral
import Langlands.Representation.NormalizedIntertwining.AffineParameterPullback
import Langlands.Representation.NormalizedIntertwining.PermutedDataTransport
import Langlands.Endoscopy.TwistedGL.PinnedMeasureProof
import Langlands.Endoscopy.TwistedGL.PinnedFactorsProof

/-!
# Pinned transport of normalized values

This file proves `PinnedValueStatement` (AGIKMS, Theorem 3.4.2, pp. 71–72): for irreducible
admissible tempered blocks and a continuous field involution `c` fixing the additive character,
the pinned pullbacks carry a normalized value for `σ` at `s` to a normalized value for `θ(σ)` at
`θ(s)`.

A normalized rational family `P` for `σ` is conjugated by the pinned pullbacks into a rational
family `conjFamily P` for `θ(σ)` (`conjFamily`). It is again a normalized presentation: the
normalizing factors are transported by `PinnedFactorsStatement`, and the defining intertwining
integrals by `integralTransport`, which changes variables along the measure-preserving
homeomorphism of `PinnedMeasureStatement`. The section formula is `conjValue_section`.
-/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear NormalizedIntertwining HarmonicAnalysis

universe u v z

section CharacterPullback

open Plancherel UnramifiedOperatorFamily

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData) (m : ℕ)

/-- The coordinate map `x ↦ (x_{m+1-i}⁻¹)_i` on `(F^×)^m`; precomposition with it carries
the unramified character of the exponent `t` to that of `θ(t)`. -/
def revInvCoordinates :
    letI := T.topology
    (Fin m → F.Carrierˣ) →ₜ* (Fin m → F.Carrierˣ) := by
  let := T.topology
  let := isTopologicalRing T
  exact
    { toFun := fun x i => (x i.rev)⁻¹
      map_one' := funext fun _ => inv_one
      map_mul' := fun x y => funext fun i => mul_inv (x i.rev) (y i.rev)
      continuous_toFun := continuous_pi fun i => (continuous_apply i.rev).inv }

theorem revInvCoordinates_mem_commonNormKernel {x : Fin m → F.Carrierˣ}
    (hx : x ∈ commonNormKernel (parameterNorms T (Fin m))) :
    letI := T.topology
    revInvCoordinates T m x ∈ commonNormKernel (parameterNorms T (Fin m)) := by
  let := T.topology
  rw [mem_commonNormKernel] at hx ⊢
  intro i
  change T.normalizedAbsUnits ((x i.rev)⁻¹) = 1
  rw [map_inv]
  have hi : T.normalizedAbsUnits (x i.rev) = 1 := hx i.rev
  rw [hi, inv_one]

variable {m}

/-- The parameter character `χ ∘ revInvCoordinates`. -/
def thetaParameterPoint (χ : ParameterCharacter T (Fin m)) : ParameterCharacter T (Fin m) :=
  letI := T.topology
  ⟨χ.val.comp (revInvCoordinates T m), by
    intro x hx
    exact χ.property (revInvCoordinates_mem_commonNormKernel T m hx)⟩

theorem spectralParameter_neg (q : ℝ) (hq : 0 < q) (a : ℂ) :
    LocalFactor.spectralParameter q hq (-a) = (LocalFactor.spectralParameter q hq a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← LocalFactor.spectralParameter_add, neg_add_cancel, LocalFactor.spectralParameter_zero])

/-- The character pullback implements `θ(t)_i = -t_{m+1-i}` on exponents. -/
theorem thetaParameterPoint_parameterPoint (t : Fin m → ℂ) :
    thetaParameterPoint T (parameterPoint T t) = parameterPoint T (thetaParameter t) := by
  let := T.topology
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro x
  let a (i : Fin m) := T.unramifiedCharacter (LocalFactor.spectralParameter
    T.residueCardinality T.residueCardinality_real_pos (t i))
  change ∏ i, a i ((x i.rev)⁻¹) = ∏ i, T.unramifiedCharacter (LocalFactor.spectralParameter
    T.residueCardinality T.residueCardinality_real_pos (-t i.rev)) (x i)
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  rw [Fin.revPerm_apply, Fin.rev_rev, spectralParameter_neg, T.unramifiedCharacter_inv,
    MonoidHom.inv_apply, map_inv]

/-- Precomposition with `thetaParameterPoint` preserves regular functions. -/
def regularFunctionThetaPullback (b : RegularFunction T (Fin m)) : RegularFunction T (Fin m) := by
  let := T.topology
  let pull : (ParameterCharacter T (Fin m) → ℂ) →ₐ[ℂ] (ParameterCharacter T (Fin m) → ℂ) :=
    AlgHom.pi fun χ => Pi.evalAlgHom ℂ (fun _ => ℂ) (thetaParameterPoint T χ)
  refine ⟨pull b.val, ?_⟩
  change b.val ∈ (unramifiedRegularFunctions (parameterNorms T (Fin m))).comap pull
  refine Algebra.adjoin_le
    (S := (unramifiedRegularFunctions (parameterNorms T (Fin m))).comap pull) ?_ b.property
  rintro _ ⟨x, rfl⟩
  have hgen : pull (unramifiedEvaluation (parameterNorms T (Fin m)) x) =
      unramifiedEvaluation (parameterNorms T (Fin m)) (revInvCoordinates T m x) := by
    funext χ
    rfl
  change pull (unramifiedEvaluation (parameterNorms T (Fin m)) x) ∈
    unramifiedRegularFunctions (parameterNorms T (Fin m))
  rw [hgen]
  exact (unramifiedEvaluationRegular (parameterNorms T (Fin m))
    (revInvCoordinates T m x)).property

theorem regularEval_thetaPullback (b : RegularFunction T (Fin m)) (t : Fin m → ℂ) :
    regularEval T (regularFunctionThetaPullback T b) t = regularEval T b (thetaParameter t) :=
  congrArg b.val (thetaParameterPoint_parameterPoint T t)

/-- Precomposition with `thetaParameterPoint` preserves polynomial operator families. -/
theorem isPolynomialOperatorOn_thetaPullback {V : Type*} {W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : ParameterCharacter T (Fin m) → V →ₗ[ℂ] W)
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T (Fin m))) (fun χ => A χ.val)) :
    letI := T.topology
    IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T (Fin m)))
      (fun χ => A (thetaParameterPoint T χ.val)) := by
  let := T.topology
  intro x
  obtain ⟨n, b, w, h⟩ := hA x
  refine ⟨n, fun j => regularFunctionThetaPullback T (b j), w, ?_⟩
  intro χ
  exact h ⟨thetaParameterPoint T χ.val, Set.mem_univ _⟩

end CharacterPullback

section Combinatorics

variable {n : ℕ}

theorem thetaWeyl_inv_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (thetaWeyl σ)⁻¹ i = (σ⁻¹ i.rev).rev := rfl

theorem thetaWeyl_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    thetaWeyl σ i = (σ i.rev).rev := rfl

/-- Reversing the blocks intertwines the permuted shapes for `σ` and `θ(σ)`. -/
theorem permutedShape_reverse_thetaWeyl (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    permutedShape B.reverse (thetaWeyl σ) = (permutedShape B σ).reverse := by
  show BlockShape.mk _ _ _ _ = BlockShape.mk _ _ _ _
  congr 1
  funext i
  change B.size ((σ⁻¹ i.rev).rev.rev) = B.size (σ⁻¹ i.rev)
  rw [Fin.rev_rev]

/-- The parameter `θ(σ)θ(s)` is `θ(σs)`, up to the cast of the shape. -/
theorem permutedParameter_thetaParameter_heq (B : BlockShape n)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ) :
    HEq (permutedParameter (B := B.reverse) (thetaWeyl σ) (thetaParameter s))
      (thetaParameter (permutedParameter (B := B) σ s)) := by
  refine params_heq_of_cast (permutedShape_reverse_thetaWeyl B σ) _ _ fun i => ?_
  change -s ((σ⁻¹ i.rev).rev.rev) = -s (σ⁻¹ i.rev)
  rw [Fin.rev_rev]

end Combinatorics

section BlocksCast

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ}

/-- The blocks `θ(σ)θ(π)` are `θ(σπ)`, up to the cast of the shape. -/
theorem permutedBlocks_thetaBlocks_heq (B : BlockShape n)
    (π : Blocks.{u,v} F.canonicalTopologicalData B) (σ : Equiv.Perm (Fin B.length)) :
    HEq (permutedBlocks (B := B.reverse) (thetaWeyl σ) (thetaBlocks F c hc hcont B π))
      (thetaBlocks F c hc hcont (permutedShape B σ) (permutedBlocks σ π)) := by
  let _ := F.canonicalTopologicalData.topology
  let _ := NormalizedIntertwining.isTopologicalRing F.canonicalTopologicalData
  refine blocks_heq_of_cast _ (permutedShape_reverse_thetaWeyl B σ) _ _ fun i => ?_
  have key : ∀ a b : Fin B.length, a = b →
      HEq (SmoothRep.pullback (glTwistContinuous c (B.size a) hc hcont) (π a))
        (SmoothRep.pullback (glTwistContinuous c (B.size b) hc hcont) (π b)) := by
    rintro a _ rfl
    rfl
  exact key _ _ (Fin.rev_rev _)

end BlocksCast

theorem thetaParameter_thetaParameter {r : ℕ} (s : Fin r → ℂ) :
    thetaParameter (thetaParameter s) = s := by
  funext i
  simp only [thetaParameter, Fin.rev_rev, neg_neg]

theorem thetaParameter_permutedParameter_heq {n : ℕ} (B : BlockShape n)
    (σ : Equiv.Perm (Fin B.length)) (s' : Fin B.length → ℂ) :
    HEq (thetaParameter (permutedParameter (B := B) σ (thetaParameter s')))
      (permutedParameter (B := B.reverse) (thetaWeyl σ) s') := by
  refine params_heq_of_cast (permutedShape_reverse_thetaWeyl B σ).symm _ _ fun i => ?_
  change -(-s' (σ⁻¹ i.rev).rev) = s' ((σ⁻¹ i.rev).rev)
  rw [neg_neg]

section Conjugation

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ}

local notation "T" => F.canonicalTopologicalData

/-- A chosen pinned pullback; any two agree. -/
def pinnedChoice (B : BlockShape n) (π : Blocks.{u,v} T B) (s : Fin B.length → ℂ) :
    PinnedPullback F c hc hcont B π s :=
  Classical.choice (pinnedPullback.{u,v,z} F c hc hcont B π s).1

theorem pinnedPullback_eq {B : BlockShape n} {π : Blocks.{u,v} T B} {s : Fin B.length → ℂ}
    (P Q : PinnedPullback F c hc hcont B π s) : P = Q :=
  (pinnedPullback.{u,v,z} F c hc hcont B π s).2.elim P Q

theorem PinnedPullback.eval_symm {B : BlockShape n} {π : Blocks.{u,v} T B}
    {s : Fin B.length → ℂ} (P : PinnedPullback F c hc hcont B π s)
    (f' : induced T B.reverse (thetaBlocks F c hc hcont B π) (thetaParameter s))
    (g : GeneralLinear n F.Carrier) :
    inducedEval (P.equiv.toLinearEquiv.symm f') g =
      (thetaTensor F c hc hcont B π).symm (inducedEval f' (glTwist c n hc g)) := by
  have h := P.eval (P.equiv.toLinearEquiv.symm f') (glTwist c n hc g)
  rw [LinearEquiv.apply_symm_apply, glTwist_glTwist] at h
  rw [h, LinearEquiv.symm_apply_apply]

theorem blockTensorCast_refl {B : BlockShape n} {π : Blocks.{u,v} T B} (x : BlockTensor T B π) :
    blockTensorCast T rfl (HEq.refl π) x = x := rfl

include hcont in
/-- The pinned twist preserves `GL_n(O_F)`. -/
theorem glTwist_mem_maximalCompact {k : GeneralLinear n F.Carrier}
    (hk : k ∈ maximalCompact T n) : glTwist c n hc k ∈ maximalCompact T n := by
  have hi : letI := (T).topology; Continuous c.toRingEquiv.symm := by
    let := (T).topology
    have he : (c.toRingEquiv.symm : F.Carrier → F.Carrier) = c := by
      funext x
      apply c.injective
      exact (c.apply_symm_apply x).trans
        (congrArg (fun e : F.Carrier ≃ₐ[K] F.Carrier => e x) hc).symm
    rw [he]
    exact hcont
  have hnorm : ∀ x, (T).normalizedAbs (c x) = (T).normalizedAbs x := fun x => by
    let := (T).topology
    let := (T).valuativeRel
    let := (T).localField
    rw [← (T).residueNormalizedAbsoluteValue_eq_normalizedAbs,
      ← (T).residueNormalizedAbsoluteValue_eq_normalizedAbs]
    exact LocalField.residueNormalizedAbsoluteValue_map c.toRingEquiv hcont hi x
  have hcI : ∀ x ∈ (T).Integers, c x ∈ (T).Integers := fun x hx => by
    apply ((T).normalizedAbs_le_one_iff_mem_integers _).mp
    rw [hnorm]
    exact ((T).normalizedAbs_le_one_iff_mem_integers _).mpr hx
  have hs : ∀ k : ℕ, ((-1 : F.Carrier) ^ k) ∈ (T).Integers := fun k =>
    pow_mem (neg_mem (one_mem _)) k
  rw [maximalCompact, GeneralLinearGroup.mem_integralSubgroup] at hk ⊢
  obtain ⟨h1, h2⟩ := hk
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [glTwist_entry]
    exact mul_mem (mul_mem (hs _) (hs _)) (hcI _ (h2 _ _))
  · rw [← map_inv, glTwist_entry, inv_inv]
    exact mul_mem (mul_mem (hs _) (hs _)) (hcI _ (h1 _ _))

/-- The pinned twist on `GL_n(O_F)`. -/
def compactTwist (k : maximalCompact T n) : maximalCompact T n :=
  ⟨glTwist c n hc k, glTwist_mem_maximalCompact F c hc hcont k.property⟩

/-- Precompose a chart with the pinned twist of `GL_n(O_F)` and apply `J` to the values. -/
def twistChart {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (J : V →ₗ[ℂ] W) : (maximalCompact T n → V) →ₗ[ℂ] (maximalCompact T n → W) where
  toFun Φ k := J (Φ (compactTwist F c hc hcont k))
  map_add' _ _ := funext fun _ => map_add J _ _
  map_smul' _ _ := funext fun _ => map_smul J _ _

variable (B : BlockShape n) (π : Blocks.{u,v} F.canonicalTopologicalData B)
  (σ : Equiv.Perm (Fin B.length))

theorem repEquiv_apply {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}
    (E : ρ.Equiv ρ') (g : G) (v : V) :
    E.toLinearEquiv (ρ g v) = ρ' g (E.toLinearEquiv v) :=
  E.toIntertwiningMap.isIntertwining _ _ g v

theorem repEquiv_coe_apply {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}
    (E : ρ.Equiv ρ') (g : G) (v : V) :
    E (ρ g v) = ρ' g (E v) :=
  E.toIntertwiningMap.isIntertwining _ _ g v

theorem repEquiv_symm_apply {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}
    (E : ρ.Equiv ρ') (g : G) (w : W) :
    E.toLinearEquiv.symm (ρ' g w) = ρ g (E.toLinearEquiv.symm w) := by
  apply E.toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply, repEquiv_apply, LinearEquiv.apply_symm_apply]

/-- `I(θπ, s') → I(π, θs')`: the inverse pinned pullback after identifying `s'` with `θθs'`. -/
def sourceMap (s' : Fin B.length → ℂ) :
    induced T B.reverse (thetaBlocks F c hc hcont B π) s' →ₗ[ℂ]
      induced T B π (thetaParameter s') :=
  (pinnedChoice F c hc hcont B π (thetaParameter s')).equiv.toLinearEquiv.symm.toLinearMap ∘ₗ
    (inducedCast T (B := B.reverse) rfl HEq.rfl
      (heq_of_eq (thetaParameter_thetaParameter s').symm)).toLinearEquiv.toLinearMap

/-- `I(σπ, σθs') → I(θ(σ)θπ, θ(σ)s')`: the pinned pullback followed by the cast of the shape. -/
def targetMap (s' : Fin B.length → ℂ) :
    induced T (permutedShape B σ) (permutedBlocks σ π)
        (permutedParameter σ (thetaParameter s')) →ₗ[ℂ]
      induced T (permutedShape B.reverse (thetaWeyl σ))
        (permutedBlocks (B := B.reverse) (thetaWeyl σ) (thetaBlocks F c hc hcont B π))
        (permutedParameter (B := B.reverse) (thetaWeyl σ) s') :=
  (inducedCast T (permutedShape_reverse_thetaWeyl B σ).symm
      (permutedBlocks_thetaBlocks_heq F c hc hcont B π σ).symm
      (thetaParameter_permutedParameter_heq B σ s')).toLinearEquiv.toLinearMap ∘ₗ
    (pinnedChoice F c hc hcont (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ (thetaParameter s'))).equiv.toLinearEquiv.toLinearMap

theorem sourceMap_apply (s' : Fin B.length → ℂ)
    (f' : induced T B.reverse (thetaBlocks F c hc hcont B π) s') :
    sourceMap F c hc hcont B π s' f' =
      (pinnedChoice F c hc hcont B π (thetaParameter s')).equiv.toLinearEquiv.symm
        (inducedCast T (B := B.reverse) rfl HEq.rfl
          (heq_of_eq (thetaParameter_thetaParameter s').symm) f') := rfl

theorem targetMap_apply (s' : Fin B.length → ℂ)
    (y : induced T (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ (thetaParameter s'))) :
    targetMap F c hc hcont B π σ s' y =
      inducedCast T (permutedShape_reverse_thetaWeyl B σ).symm
        (permutedBlocks_thetaBlocks_heq F c hc hcont B π σ).symm
        (thetaParameter_permutedParameter_heq B σ s')
        ((pinnedChoice F c hc hcont (permutedShape B σ) (permutedBlocks σ π)
          (permutedParameter σ (thetaParameter s'))).equiv.toLinearEquiv y) := rfl

theorem sourceMap_eval (s' : Fin B.length → ℂ)
    (f' : induced T B.reverse (thetaBlocks F c hc hcont B π) s') (g : GeneralLinear n F.Carrier) :
    inducedEval (sourceMap F c hc hcont B π s' f') g =
      (thetaTensor F c hc hcont B π).symm (inducedEval f' (glTwist c n hc g)) := by
  rw [sourceMap_apply]
  refine (PinnedPullback.eval_symm F c hc hcont _ _ _).trans (congrArg _ ?_)
  exact (inducedCast_eval T (B := B.reverse) rfl HEq.rfl _ f' _).trans (blockTensorCast_refl F _)

theorem targetMap_eval (s' : Fin B.length → ℂ)
    (y : induced T (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ (thetaParameter s'))) (g : GeneralLinear n F.Carrier) :
    inducedEval (targetMap F c hc hcont B π σ s' y) g =
      blockTensorCast T (permutedShape_reverse_thetaWeyl B σ).symm
        (permutedBlocks_thetaBlocks_heq F c hc hcont B π σ).symm
        (thetaTensor F c hc hcont (permutedShape B σ) (permutedBlocks σ π)
          (inducedEval y (glTwist c n hc g))) := by
  rw [targetMap_apply]
  erw [inducedCast_eval, PinnedPullback.eval]

theorem sourceMap_intertwines (s' : Fin B.length → ℂ)
    (f' : induced T B.reverse (thetaBlocks F c hc hcont B π) s') (g : GeneralLinear n F.Carrier) :
    letI := (T).topology
    sourceMap F c hc hcont B π s'
        ((induced T B.reverse (thetaBlocks F c hc hcont B π) s').representation g f') =
      (induced T B π (thetaParameter s')).representation (glTwist c n hc g)
        (sourceMap F c hc hcont B π s' f') := by
  rw [sourceMap_apply, sourceMap_apply, repEquiv_coe_apply]
  erw [repEquiv_symm_apply]
  rfl

theorem targetMap_intertwines (s' : Fin B.length → ℂ)
    (y : induced T (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ (thetaParameter s'))) (g : GeneralLinear n F.Carrier) :
    letI := (T).topology
    targetMap F c hc hcont B π σ s'
        ((induced T (permutedShape B σ) (permutedBlocks σ π)
          (permutedParameter σ (thetaParameter s'))).representation (glTwist c n hc g) y) =
      (induced T (permutedShape B.reverse (thetaWeyl σ))
        (permutedBlocks (B := B.reverse) (thetaWeyl σ) (thetaBlocks F c hc hcont B π))
        (permutedParameter (B := B.reverse) (thetaWeyl σ) s')).representation g
        (targetMap F c hc hcont B π σ s' y) := by
  rw [targetMap_apply, targetMap_apply]
  have h := repEquiv_apply (pinnedChoice F c hc hcont (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ (thetaParameter s'))).equiv g y
  erw [h, repEquiv_coe_apply]

/-- Conjugation of a map `I(π, θ s') → I(σπ, σθs')` by the pinned pullbacks of the two
sides, cast to the target `I(θ(σ)θπ, θ(σ)s')`. -/
def conjNum (s' : Fin B.length → ℂ)
    (M : InducedMap T B π (thetaParameter s') (permutedBlocks σ π)
      (permutedParameter σ (thetaParameter s'))) :
    InducedMap T B.reverse (thetaBlocks F c hc hcont B π) s'
      (permutedBlocks (B := B.reverse) (thetaWeyl σ) (thetaBlocks F c hc hcont B π))
      (permutedParameter (B := B.reverse) (thetaWeyl σ) s') :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (targetMap F c hc hcont B π σ s' ∘ₗ M.toLinearMap ∘ₗ sourceMap F c hc hcont B π s')
    fun g f' => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Representation.IntertwiningMap.coe_toLinearMap]
      rw [sourceMap_intertwines, Representation.IntertwiningMap.isIntertwining,
        targetMap_intertwines]

theorem conjNum_apply (s' : Fin B.length → ℂ)
    (M : InducedMap T B π (thetaParameter s') (permutedBlocks σ π)
      (permutedParameter σ (thetaParameter s')))
    (f' : induced T B.reverse (thetaBlocks F c hc hcont B π) s') :
    conjNum F c hc hcont B π σ s' M f' =
      targetMap F c hc hcont B π σ s' (M (sourceMap F c hc hcont B π s' f')) := rfl

theorem conjNum_smul (s' : Fin B.length → ℂ) (a : ℂ)
    (M : InducedMap T B π (thetaParameter s') (permutedBlocks σ π)
      (permutedParameter σ (thetaParameter s'))) :
    conjNum F c hc hcont B π σ s' (a • M) = a • conjNum F c hc hcont B π σ s' M := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f'
  rw [Representation.IntertwiningMap.toLinearMap_apply, Representation.IntertwiningMap.toLinearMap_apply, Representation.IntertwiningMap.smul_apply, conjNum_apply, conjNum_apply,
    Representation.IntertwiningMap.smul_apply, map_smul]

/-- The source chart map `Φ ↦ θ⁻¹ ∘ Φ ∘ θ` on the compact picture. -/
abbrev sourceChart :
    CompactChart T B.reverse (thetaBlocks F c hc hcont B π) →ₗ[ℂ] CompactChart T B π :=
  twistChart F c hc hcont (thetaTensor F c hc hcont B π).symm.toLinearMap

/-- The target chart map: the twist of the compact picture of `I(σπ, ·)`, cast to the shape
of `θ(σ)θ(π)`. -/
abbrev targetChart :
    CompactChart T (permutedShape B σ) (permutedBlocks σ π) →ₗ[ℂ]
      CompactChart T (permutedShape B.reverse (thetaWeyl σ))
        (permutedBlocks (B := B.reverse) (thetaWeyl σ) (thetaBlocks F c hc hcont B π)) :=
  twistChart F c hc hcont ((blockTensorCast T (permutedShape_reverse_thetaWeyl B σ).symm
      (permutedBlocks_thetaBlocks_heq F c hc hcont B π σ).symm).toLinearMap ∘ₗ
    (thetaTensor F c hc hcont (permutedShape B σ) (permutedBlocks σ π)).toLinearMap)

theorem compactRestriction_sourceMap (s' : Fin B.length → ℂ)
    (f' : induced T B.reverse (thetaBlocks F c hc hcont B π) s') :
    compactRestriction (sourceMap F c hc hcont B π s' f') =
      sourceChart F c hc hcont B π (compactRestriction f') := by
  funext k
  exact sourceMap_eval F c hc hcont B π s' f' k

theorem compactRestriction_targetMap (s' : Fin B.length → ℂ)
    (y : induced T (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ (thetaParameter s'))) :
    compactRestriction (targetMap F c hc hcont B π σ s' y) =
      targetChart F c hc hcont B π σ (compactRestriction y) := by
  funext k
  exact targetMap_eval F c hc hcont B π σ s' y k

/-- The conjugate of a rational family of maps `I(π, s) → I(σπ, σs)` by the pinned
pullbacks: a rational family of maps `I(θπ, s') → I(θ(σ)θπ, θ(σ)s')`. -/
def conjFamily (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) :
    RationalFamily (thetaBlocks F c hc hcont B π)
      (permutedBlocks (B := B.reverse) (thetaWeyl σ) (thetaBlocks F c hc hcont B π)) id
      (permutedParameter (B := B.reverse) (thetaWeyl σ)) where
  den := regularFunctionThetaPullback T P.den
  den_ne_zero := by
    obtain ⟨t, ht⟩ := P.den_ne_zero
    refine ⟨thetaParameter t, fun h0 => ht ?_⟩
    have h := regularEval_thetaPullback T P.den (thetaParameter t)
    rw [thetaParameter_thetaParameter] at h
    exact h.symm.trans h0
  chartNumerator χ := targetChart F c hc hcont B π σ ∘ₗ
    P.chartNumerator (thetaParameterPoint T χ) ∘ₗ sourceChart F c hc hcont B π
  chartNumerator_polynomial := by
    let := (T).topology
    exact ((isPolynomialOperatorOn_thetaPullback T _ P.chartNumerator_polynomial).precomp _).postcomp _
  num s' := conjNum F c hc hcont B π σ s' (P.num (thetaParameter s'))
  chart s' f' := by
    have h1 := compactRestriction_targetMap F c hc hcont B π σ s'
      (P.num (thetaParameter s') (sourceMap F c hc hcont B π s' f'))
    have h2 := P.chart (thetaParameter s') (sourceMap F c hc hcont B π s' f')
    have h3 := compactRestriction_sourceMap F c hc hcont B π s' f'
    refine h1.trans (congrArg (targetChart F c hc hcont B π σ) (h2.trans ?_))
    rw [h3]
    exact congrArg (fun χ => P.chartNumerator χ (sourceChart F c hc hcont B π (compactRestriction f')))
      (thetaParameterPoint_parameterPoint T (m := B.length) s').symm

theorem conjFamily_denAt (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (s' : Fin B.length → ℂ) :
    (conjFamily F c hc hcont B π σ P).denAt s' = P.denAt (thetaParameter s') :=
  regularEval_thetaPullback T P.den s'

theorem conjFamily_num (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (s' : Fin B.length → ℂ) :
    (conjFamily F c hc hcont B π σ P).num s' =
      conjNum F c hc hcont B π σ s' (P.num (thetaParameter s')) := rfl

theorem conjFamily_value (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (s' : Fin B.length → ℂ) :
    (conjFamily F c hc hcont B π σ P).value s' =
      conjNum F c hc hcont B π σ s' (P.value (thetaParameter s')) := by
  change ((conjFamily F c hc hcont B π σ P).denAt s')⁻¹ • (conjFamily F c hc hcont B π σ P).num s' =
    conjNum F c hc hcont B π σ s' ((P.denAt (thetaParameter s'))⁻¹ • P.num (thetaParameter s'))
  rw [conjFamily_denAt, conjFamily_num, conjNum_smul]

end Conjugation

section ValueTransport

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ}

local notation "T" => F.canonicalTopologicalData

theorem blockTensorCast_cancel {B D : BlockShape n} (h : B = D) {ρ : Blocks.{u,v} T B}
    {τ : Blocks.{u,v} T D} (hρ : HEq ρ τ) (x : BlockTensor T D τ) :
    blockTensorCast T h hρ (blockTensorCast T h.symm hρ.symm x) = x := by
  subst h
  have h' := eq_of_heq hρ
  subst h'
  rfl

theorem rationalFamily_value_eval_congr {ι : Type} [Fintype ι] {B B' : BlockShape n}
    {π : Blocks.{u,v} T B} {π' : Blocks.{u,v} T B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
    {θ' : (ι → ℂ) → Fin B'.length → ℂ} (P : RationalFamily π π' θ θ') {t₁ t₂ : ι → ℂ}
    (h : t₁ = t₂) (x : induced T B π (θ t₁)) (y : induced T B π (θ t₂))
    (hxy : ∀ g, inducedEval x g = inducedEval y g) (g : GeneralLinear n F.Carrier) :
    inducedEval (P.value t₁ x) g = inducedEval (P.value t₂ y) g := by
  subst h
  rw [induced_ext T hxy]

variable (B : BlockShape n) (π : Blocks.{u,v} F.canonicalTopologicalData B)
  (σ : Equiv.Perm (Fin B.length))

theorem sourceMap_equiv_eval (s : Fin B.length → ℂ) (P' : PinnedPullback F c hc hcont B π s)
    (f : induced T B π s) (g : GeneralLinear n F.Carrier) :
    inducedEval (sourceMap F c hc hcont B π (thetaParameter s) (P'.equiv.toLinearEquiv f)) g =
      inducedEval f g := by
  have h1 := P'.eval f (glTwist c n hc g)
  rw [glTwist_glTwist] at h1
  exact (sourceMap_eval F c hc hcont B π (thetaParameter s) _ g).trans
    ((congrArg _ h1).trans (LinearEquiv.symm_apply_apply _ _))

/-- The section formula: the conjugated value at `θ(s)`, cast to the shape of `θ(σπ)`, is the
transport `Q ∘ A ∘ P⁻¹` of the value `A` at `s` by the pinned pullbacks `P`, `Q`. -/
theorem conjValue_section (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (s : Fin B.length → ℂ) (P' : PinnedPullback F c hc hcont B π s)
    (Q' : PinnedPullback F c hc hcont (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ s))
    (f : induced T B π s) :
    inducedCast T (permutedShape_reverse_thetaWeyl B σ)
        (permutedBlocks_thetaBlocks_heq F c hc hcont B π σ)
        (permutedParameter_thetaParameter_heq B σ s)
        ((conjFamily F c hc hcont B π σ P).value (thetaParameter s) (P'.equiv.toLinearEquiv f)) =
      Q'.equiv.toLinearEquiv (P.value s f) := by
  apply induced_ext
  intro g
  have e1 : inducedEval ((conjFamily F c hc hcont B π σ P).value (thetaParameter s)
      (P'.equiv.toLinearEquiv f)) g =
      inducedEval (targetMap F c hc hcont B π σ (thetaParameter s)
        (P.value (thetaParameter (thetaParameter s))
          (sourceMap F c hc hcont B π (thetaParameter s) (P'.equiv.toLinearEquiv f)))) g :=
    congrArg (fun M => inducedEval (M (P'.equiv.toLinearEquiv f)) g)
      (conjFamily_value F c hc hcont B π σ P (thetaParameter s))
  have e2 := targetMap_eval F c hc hcont B π σ (thetaParameter s)
    (P.value (thetaParameter (thetaParameter s))
      (sourceMap F c hc hcont B π (thetaParameter s) (P'.equiv.toLinearEquiv f))) g
  have e3 := rationalFamily_value_eval_congr F P (thetaParameter_thetaParameter s) _ f
    (sourceMap_equiv_eval F c hc hcont B π s P' f) (glTwist c n hc g)
  refine (inducedCast_eval T _ _ _ _ g).trans ?_
  refine (congrArg _ (e1.trans e2)).trans ?_
  refine (blockTensorCast_cancel F _ _ _).trans ?_
  refine (congrArg _ e3).trans ?_
  exact (Q'.eval (P.value s f) g).symm

end ValueTransport

/-- Transport of the defining intertwining integrals by the pinned pullbacks: if `M` is given by
the intertwining integral for `σ` at `θ(s')`, its conjugate is given by the intertwining integral
for `θ(σ)` at `s'`. -/
def IntegralTransport : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n) (π : Blocks.{u, max u v} F.canonicalTopologicalData B)
    (σ : Equiv.Perm (Fin B.length)) (s' : Fin B.length → ℂ)
    (M : InducedMap F.canonicalTopologicalData B π (thetaParameter s') (permutedBlocks σ π)
      (permutedParameter σ (thetaParameter s'))),
    letI := F.canonicalTopologicalData.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    IsIntertwiningIntegral.{u, max u v} ν.val.measure σ π (thetaParameter s') M →
      IsIntertwiningIntegral.{u, max u v} ν.val.measure (B := B.reverse) (thetaWeyl σ)
        (thetaBlocks F c hc hcont B π) s' (conjNum F c hc hcont B π σ s' M)

section NormalizedTransport

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n) (π : Blocks.{u, max u v} F.canonicalTopologicalData B)
    (σ : Equiv.Perm (Fin B.length))

local notation "T" => F.canonicalTopologicalData

theorem mem_permutationInversions_theta {i j : Fin B.length}
    (h : (i, j) ∈ permutationInversions B.length σ) :
    (j.rev, i.rev) ∈ permutationInversions B.reverse.length (thetaWeyl σ) := by
  have h' := (mem_permutationInversions_iff _ σ (i, j)).mp h
  refine (mem_permutationInversions_iff B.length (thetaWeyl σ) (j.rev, i.rev)).mpr
    ⟨Fin.rev_lt_rev.mpr h'.1, ?_⟩
  change (σ i.rev.rev).rev < (σ j.rev.rev).rev
  rw [Fin.rev_rev, Fin.rev_rev]
  exact Fin.rev_lt_rev.mpr h'.2

theorem conjFamily_isSelfDualUnnormalized (hI : IntegralTransport.{u,v,z})
    (P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (h : IsSelfDualUnnormalizedPresentation.{u,v} F ψ ν σ π P₀) :
    IsSelfDualUnnormalizedPresentation.{u,v} F ψ ν (B := B.reverse) (thetaWeyl σ)
      (thetaBlocks F c hc hcont B π) (conjFamily F c hc hcont B π σ P₀) := by
  obtain ⟨c₀, hc₀⟩ := h
  refine ⟨c₀, fun s' hs' => ?_⟩
  have hs : ∀ ij ∈ permutationInversions B.length σ,
      c₀ < (thetaParameter s' ij.1 - thetaParameter s' ij.2).re := by
    rintro ⟨i, j⟩ hij
    have h' := hs' _ (mem_permutationInversions_theta B σ hij)
    change c₀ < (-s' i.rev - -s' j.rev).re
    have he : -s' i.rev - -s' j.rev = s' j.rev - s' i.rev := by ring
    rw [he]
    exact h'
  obtain ⟨hreg, hint⟩ := hc₀ (thetaParameter s') hs
  refine ⟨?_, ?_⟩
  · change (conjFamily F c hc hcont B π σ P₀).denAt s' ≠ 0
    exact fun h0 => hreg ((conjFamily_denAt F c hc hcont B π σ P₀ s').symm.trans h0)
  · have key := hI F c hc hcont ψ ν B π σ s' _ hint
    convert key using 1
    exact conjFamily_value F c hc hcont B π σ P₀ s'

theorem conjFamily_isNormalizedPresentation (hF : PinnedFactorsStatement.{u,v,z})
    (hI : IntegralTransport.{u,v,z}) (hψ : ∀ x, ψ (c x) = ψ x)
    (hπ : letI := (T).topology
      ∀ i, (π i).representation.IsIrreducible ∧ (π i).IsAdmissible ∧
        (T).IsTempered (π i).representation)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (hP : IsNormalizedPresentation.{u,v} F ψ ν σ π P) :
    IsNormalizedPresentation.{u,v} F ψ ν (B := B.reverse) (thetaWeyl σ)
      (thetaBlocks F c hc hcont B π) (conjFamily F c hc hcont B π σ P) := by
  obtain ⟨L, e, P₀, hLe, hP₀, hclear⟩ := hP
  have hFB := (hF F c hc hcont ψ ν hψ).2 B π σ L e hπ hLe
  have hU1 := conjFamily_isSelfDualUnnormalized F c hc hcont ψ ν B π σ
  have hU := hU1 hI P₀ hP₀
  refine ⟨thetaPairs L, thetaPairs e, conjFamily F c hc hcont B π σ P₀, hFB.1, hU, fun s' => ?_⟩
  have hN : normalizingNumerator T (thetaWeyl σ) (thetaPairs L) s' =
      normalizingNumerator T σ L (thetaParameter s') :=
    (congrArg (normalizingNumerator T (thetaWeyl σ) (thetaPairs L))
      (thetaParameter_thetaParameter s').symm).trans (hFB.2 (thetaParameter s')).1
  have hD : normalizingDenominator T (thetaWeyl σ) (thetaPairs L) (thetaPairs e) s' =
      normalizingDenominator T σ L e (thetaParameter s') :=
    (congrArg (normalizingDenominator T (thetaWeyl σ) (thetaPairs L) (thetaPairs e))
      (thetaParameter_thetaParameter s').symm).trans (hFB.2 (thetaParameter s')).2
  have key := (conjNum_smul F c hc hcont B π σ s' _ (P.num (thetaParameter s'))).symm.trans
    ((congrArg (conjNum F c hc hcont B π σ s') (hclear (thetaParameter s'))).trans
      (conjNum_smul F c hc hcont B π σ s' _ (P₀.num (thetaParameter s'))))
  refine (congrArg₂ (· • ·) ?_ rfl).trans (key.trans (congrArg₂ (· • ·) ?_ rfl))
  · exact congrArg₂ (· * ·) hN (conjFamily_denAt F c hc hcont B π σ P₀ s')
  · exact congrArg₂ (· * ·) (conjFamily_denAt F c hc hcont B π σ P s').symm hD.symm

end NormalizedTransport

/-- The pinned transport of normalized values, from the transport of the normalizing factors
and of the intertwining integrals. -/
theorem pinnedValue_of (hF : PinnedFactorsStatement.{u,v,z}) (hI : IntegralTransport.{u,v,z}) :
    PinnedValueStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont ψ ν n B D σ π s τ t A T hψ hπ hA
  obtain ⟨h, hτ, hst, R, hR, hAR⟩ := hA
  subst hAR
  subst h
  obtain rfl := eq_of_heq hτ
  obtain rfl := eq_of_heq hst
  obtain ⟨P, hP, hreg, rfl⟩ := hR
  refine ⟨(inducedCast T (permutedShape_reverse_thetaWeyl B σ)
      (permutedBlocks_thetaBlocks_heq F c hc hcont B π σ)
      (permutedParameter_thetaParameter_heq B σ s)).toIntertwiningMap.comp
      ((conjFamily F c hc hcont B π σ P).value (thetaParameter s)), ?_, fun P' Q' f => ?_⟩
  · refine ⟨permutedShape_reverse_thetaWeyl B σ, permutedBlocks_thetaBlocks_heq F c hc hcont B π σ,
      permutedParameter_thetaParameter_heq B σ s, _,
      ⟨conjFamily F c hc hcont B π σ P,
        conjFamily_isNormalizedPresentation F c hc hcont ψ ν B π σ hF hI hψ hπ P hP, ?_, rfl⟩, rfl⟩
    change (conjFamily F c hc hcont B π σ P).denAt (thetaParameter s) ≠ 0
    intro h0
    apply hreg
    exact ((congrArg P.denAt (thetaParameter_thetaParameter s)).symm.trans
      (conjFamily_denAt F c hc hcont B π σ P (thetaParameter s)).symm).trans h0
  · exact conjValue_section F c hc hcont B π σ P s P' Q' f

/-! ### The pinned twist of the Weyl representatives -/

section WeylTwist

variable {n : ℕ}

private theorem thetaWeyl_rev (w : Equiv.Perm (Fin n)) (j : Fin n) :
    thetaWeyl w j.rev = (w j).rev := by
  change (w j.rev.rev).rev = _
  rw [Fin.rev_rev]

/-- Reversal exchanges inversions starting and ending at a given coordinate. -/
private theorem titsExponent_rev (w : Equiv.Perm (Fin n)) (j : Fin n) :
    titsExponent (thetaWeyl w) j.rev + (w j).val = titsExponent w j + j.val := by
  let s := Finset.univ.filter fun k => k < j
  let t := Finset.univ.filter fun k => w k < w j
  have hs : s.card = j.val := by
    rw [← Fin.card_Iio]
    exact Finset.card_equiv (Equiv.refl _) (by simp [s])
  have ht : t.card = (w j).val := by
    rw [← Fin.card_Iio]
    exact Finset.card_equiv w (by simp [t])
  have h₁ : titsExponent (thetaWeyl w) j.rev + (s ∩ t).card = s.card := by
    refine (congrArg₂ (· + ·) ?_ ?_).trans
      (s.card_filter_add_card_filter_not (fun k => w j < w k))
    · symm
      apply Finset.card_equiv Fin.revPerm
      intro k
      change _ ↔ k.rev ∈ _
      simp [s, thetaWeyl_rev, Fin.rev_lt_rev]
    · congr 1
      ext k
      simp only [s, t, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hk => ⟨fun h => h.not_gt,
        fun h => lt_of_le_of_ne (le_of_not_gt h) (w.injective.ne hk.ne)⟩
  have h₂ : titsExponent w j + (s ∩ t).card = t.card := by
    refine (congrArg₂ (· + ·) ?_ ?_).trans
      (t.card_filter_add_card_filter_not (fun k => j < k))
    · simp only [t, titsExponent, Finset.filter_filter, and_comm]
    · congr 1
      ext k
      simp only [s, t, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [and_comm]
      exact and_congr_right fun hk => ⟨fun h => h.not_gt,
        fun h => lt_of_le_of_ne (le_of_not_gt h) (fun e => hk.ne (congrArg w e))⟩
  omega

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {K : Type z} [Field K] [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier)
  (hc : c * c = 1)

private theorem titsLift_entry (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    titsLift F w i j = if w j = i then (-1 : F.Carrier) ^ titsExponent w j else 0 := by
  change ((permutation n F.Carrier w).val *
    Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent w j)) i j = _
  rw [Matrix.mul_diagonal]
  change permutation n F.Carrier w i j * _ = _
  rw [permutation_entry]
  split <;> simp

private theorem inverseTranspose_titsLift (w : Equiv.Perm (Fin n)) :
    inverseTranspose n F.Carrier (titsLift F w) = titsLift F w := by
  rw [titsLift, map_mul, inverseTranspose_permutation]
  congr 1
  apply Units.ext
  exact Matrix.diagonal_transpose _

/-- The pinned twist of a Tits lift is the Tits lift of the reversed permutation. -/
theorem glTwist_titsLift (w : Equiv.Perm (Fin n)) :
    glTwist c n hc (titsLift F w) = titsLift F (thetaWeyl w) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  obtain ⟨j, rfl⟩ := Fin.rev_surjective j
  rw [glTwist_entry, Fin.rev_rev, Fin.rev_rev, ← inverseTranspose_entry,
    inverseTranspose_titsLift, titsLift_entry, titsLift_entry, thetaWeyl_rev]
  simp only [Fin.rev_inj]
  split
  · next h =>
    subst i
    have hsign : (w j).rev.val + j.rev.val + titsExponent w j =
        titsExponent (thetaWeyl w) j.rev + (j.rev.val + j.rev.val) := by
      have := titsExponent_rev w j
      rw [Fin.val_rev, Fin.val_rev]
      omega
    rw [map_pow, map_neg, map_one, ← pow_add, ← pow_add, hsign, pow_add,
      pow_add, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  · rw [map_zero, mul_zero]

end WeylTwist

/-! ### Reversed shapes and block permutations -/

section ReversedShapes

variable {n : ℕ}

private theorem thetaWeyl_mul (a b : Equiv.Perm (Fin n)) :
    thetaWeyl (a * b) = thetaWeyl a * thetaWeyl b := by
  ext j
  simp only [Equiv.Perm.mul_apply, thetaWeyl_apply, Fin.rev_rev]

private theorem thetaWeyl_inv (a : Equiv.Perm (Fin n)) : thetaWeyl a⁻¹ = (thetaWeyl a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← thetaWeyl_mul, inv_mul_cancel]
  ext j
  simp only [thetaWeyl_apply, Equiv.Perm.one_apply, Fin.rev_rev]

/-- The offsets of a block in a shape and in its reverse fill the coordinates. -/
private theorem reverse_runOffset_add (C : BlockShape n) (i : Fin C.length) :
    C.reverse.runOffset i.rev.val + C.runOffset i.val + C.size i = n := by
  have h := C.runOffset_reverse_add i.rev.isLt.le
  rw [show C.length - i.rev.val = i.val + 1 by rw [Fin.val_rev]; omega,
    BlockShape.runOffset_succ, BlockShape.runSize, dite_eq_left i.isLt, Fin.eta] at h
  omega

private theorem rev_index (C : BlockShape n) (i : Fin C.length) (a : Fin (C.size i.rev)) :
    (C.reverse.index i a).rev = C.index i.rev a.rev := by
  have h := C.runOffset_reverse_add i.isLt.le
  rw [show C.length - i.val = i.rev.val + 1 by rw [Fin.val_rev]; omega,
    BlockShape.runOffset_succ, BlockShape.runSize, dite_eq_left i.rev.isLt, Fin.eta] at h
  apply Fin.ext
  change (C.reverse.indexEquiv ⟨i, a⟩).rev.val = (C.indexEquiv ⟨i.rev, a.rev⟩).val
  rw [Fin.val_rev, C.reverse.val_indexEquiv_eq i a, C.val_indexEquiv_eq i.rev a.rev, Fin.val_rev a]
  have ha := a.isLt
  omega

/-- Reversing a reordered shape reorders the reversed shape by the conjugated permutation. -/
private theorem permute_reverse (B : BlockShape n) (e : Equiv.Perm (Fin B.length)) :
    (B.permute e).reverse = B.reverse.permute (thetaWeyl e) := by
  have hs : ∀ i, B.size (e i.rev) = B.size (thetaWeyl e i).rev := fun i => by
    rw [thetaWeyl_apply, Fin.rev_rev]
  change BlockShape.mk B.length (fun i => B.size (e i.rev)) _ _ =
    BlockShape.mk B.length (fun i => B.size (thetaWeyl e i).rev) _ _
  have h : (fun i => B.size (e i.rev)) = fun i => B.size (thetaWeyl e i).rev := funext hs
  simp only [h]

/-- The value of a block permutation, read off from block offsets. -/
private theorem blockPermutation_val (C : BlockShape n) (e : Equiv.Perm (Fin C.length))
    (k : Fin C.length) (a : ℕ) (ha : a < C.size (e k)) (y : Fin n)
    (hy : y.val = C.runOffset (e k).val + a) :
    (C.blockPermutation e y).val = (C.permute e).runOffset k.val + a := by
  have hy' : y = C.index (e k) ⟨a, ha⟩ := by
    apply Fin.ext
    rw [hy]
    exact (C.val_indexEquiv_eq (e k) ⟨a, ha⟩).symm
  subst hy'
  rw [BlockShape.blockPermutation_index]
  exact (C.permute e).val_indexEquiv_eq k ⟨a, ha⟩

/-- Conjugation by the longest element carries block permutations of a shape to those of
its reverse. -/
private theorem thetaWeyl_blockPermutation (B : BlockShape n) (e : Equiv.Perm (Fin B.length)) :
    thetaWeyl (B.blockPermutation e) = B.reverse.blockPermutation (thetaWeyl e) := by
  refine Equiv.ext fun y => Fin.ext ?_
  obtain ⟨⟨m, a⟩, hm⟩ := B.indexEquiv.surjective y.rev
  obtain ⟨j, rfl⟩ : ∃ j, e j.rev = m := ⟨(e.symm m).rev, by rw [Fin.rev_rev, e.apply_symm_apply]⟩
  have ha := a.isLt
  have hyrev : y.rev.val = B.runOffset (e j.rev).val + a.val := by
    rw [← hm]
    exact B.val_indexEquiv_eq _ _
  have hy := y.isLt
  have hyr : y.rev.val = n - 1 - y.val := by rw [Fin.val_rev]; omega
  have hk' := reverse_runOffset_add B (e j.rev)
  have hj' : (B.permute e).reverse.runOffset j.val + (B.permute e).runOffset j.rev.val +
      B.size (e j.rev) = n := by
    have h := (B.permute e).runOffset_reverse_add j.isLt.le
    rw [show (B.permute e).length - j.val = j.rev.val + 1 by
        change B.length - j.val = _; rw [Fin.val_rev]; omega,
      BlockShape.runOffset_succ, BlockShape.runSize,
      dite_eq_left (show j.rev.val < (B.permute e).length from j.rev.isLt), ← add_assoc] at h
    exact h
  have hleft := blockPermutation_val B e j.rev a.val ha y.rev hyrev
  have hright := blockPermutation_val B.reverse (thetaWeyl e) j (B.size (e j.rev) - 1 - a.val)
    (by
      show _ < B.size ((e j.rev).rev.rev)
      rw [Fin.rev_rev]
      omega)
    y (by
      show y.val = B.reverse.runOffset ((e j.rev).rev).val + _
      omega)
  rw [← permute_reverse] at hright
  change ((B.blockPermutation e) y.rev).rev.val = _
  rw [Fin.val_rev, hleft, hright]
  omega

end ReversedShapes

/-! ### The pinned twist of the integration data -/

section TwistedIntegrationData

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    {n : ℕ}

local notation "T" => F.canonicalTopologicalData

/-- The pinned twist of the Weyl representative of `(B.reverse, θ(σ))` is the Weyl
representative of `(B, σ)`. -/
theorem glTwist_weylRepresentative_reverse (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    glTwist c n hc (weylRepresentative (F := F) B.reverse (thetaWeyl σ)) =
      weylRepresentative (F := F) B σ := by
  have hw : thetaWeyl (B.blockPermutation σ⁻¹) =
      B.reverse.blockPermutation (thetaWeyl σ)⁻¹ :=
    (thetaWeyl_blockPermutation B σ⁻¹).trans
      (congrArg B.reverse.blockPermutation (thetaWeyl_inv σ))
  have h : glTwist c n hc (weylRepresentative (F := F) B σ) =
      weylRepresentative (F := F) B.reverse (thetaWeyl σ) :=
    (glTwist_titsLift F c hc _).trans (congrArg (titsLift F) hw)
  rw [← h, glTwist_glTwist]

private theorem sign_shift (l a b : ℕ) :
    (-1 : F.Carrier) ^ (l + a) * (-1) ^ (l + b) = (-1) ^ a * (-1) ^ b := by
  rw [pow_add, pow_add, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- On a diagonal block the two signs from its initial offset cancel. -/
theorem glTwist_leviEmbedding (C : BlockShape n) (m : C.Levi F.Carrier) :
    glTwist c n hc (C.leviEmbedding F.Carrier m) =
      C.reverse.leviEmbedding F.Carrier (fun i => glTwist c (C.size i.rev) hc (m i.rev)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro x y
  obtain ⟨⟨i, a⟩, rfl⟩ := C.reverse.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := C.reverse.indexEquiv.surjective y
  change glTwist c n hc (C.leviEmbedding F.Carrier m) (C.reverse.index i a)
      (C.reverse.index j b) =
    C.reverse.leviEmbedding F.Carrier _ (C.reverse.index i a) (C.reverse.index j b)
  rw [glTwist_entry, ← map_inv, rev_index C j b, rev_index C i a]
  by_cases hij : i = j
  · subst j
    erw [C.leviEmbedding_apply_same F.Carrier _ i.rev b.rev a.rev,
      C.reverse.leviEmbedding_apply_same, glTwist_entry]
    have hval (x : Fin (C.reverse.size i)) : (C.reverse.index i x).val =
        C.reverse.runOffset i + x.val := C.reverse.val_indexEquiv_eq i x
    rw [hval, hval, sign_shift]
    rfl
  · erw [C.leviEmbedding_apply_ne F.Carrier _ b.rev a.rev (mt Fin.rev_inj.mp (Ne.symm hij)),
      map_zero, mul_zero, C.reverse.leviEmbedding_apply_ne F.Carrier _ _ _ hij]

theorem glTwist_mem_leviSubgroup (C : BlockShape n) {g : GeneralLinear n F.Carrier}
    (hg : g ∈ C.leviSubgroup F.Carrier) : glTwist c n hc g ∈ C.reverse.leviSubgroup F.Carrier := by
  obtain ⟨m, rfl⟩ := hg
  exact ⟨_, (glTwist_leviEmbedding F c hc C m).symm⟩

/-- The pinned twist from the block diagonal subgroup of `B` to that of `B.reverse`. -/
def leviTwist (B : BlockShape n) :
    B.leviSubgroup F.Carrier →* B.reverse.leviSubgroup F.Carrier where
  toFun m := ⟨glTwist c n hc (m : GeneralLinear n F.Carrier),
    glTwist_mem_leviSubgroup F c hc B m.property⟩
  map_one' := Subtype.ext (map_one (glTwist c n hc))
  map_mul' a b := Subtype.ext
    (map_mul (glTwist c n hc) (a : GeneralLinear n F.Carrier) (b : GeneralLinear n F.Carrier))

include hcont in
theorem continuous_leviTwist (B : BlockShape n) :
    letI := (T).topology
    letI := isTopologicalRing (T)
    Continuous (leviTwist F c hc B) := by
  let := (T).topology
  let := isTopologicalRing (T)
  exact Continuous.subtype_mk
    ((glTwistContinuous c n hc hcont).continuous.comp continuous_subtype_val) _

private theorem twist_leviProjection (B : BlockShape n) (x : B.parabolic F.Carrier)
    (y : B.reverse.parabolic F.Carrier) (hy : y.val = glTwist c n hc x.val) (i : Fin B.length) :
    B.reverse.leviProjection F.Carrier y i =
      glTwist c (B.size i.rev) hc (B.leviProjection F.Carrier x i.rev) := by
  apply Units.ext
  ext a b
  erw [B.reverse.leviProjection_apply F.Carrier y i a b, hy, glTwist_entry, glTwist_entry,
    rev_index, rev_index, B.reverse.val_index_eq_blockOffset, B.reverse.val_index_eq_blockOffset]
  have h := congrArg (fun m : B.Levi F.Carrier => m i.rev b.rev a.rev)
    ((B.leviProjection F.Carrier).map_inv x)
  rw [sign_shift]
  exact congrArg (fun z => (-1 : F.Carrier) ^ a.val * (-1) ^ b.val * c z) h

include hc hcont in
private theorem twist_norm_entrywise (r : ℕ) (g : GeneralLinear r F.Carrier) :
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
private theorem twist_norm (r : ℕ) (g : GeneralLinear r F.Carrier) :
    (T).determinantNorm r (glTwist c r hc g) = ((T).determinantNorm r g)⁻¹ := by
  rw [glTwist_apply, map_mul, map_mul, map_inv, (T).determinantNorm_inverseTranspose,
    twist_norm_entrywise F c hc hcont, mul_comm _ (((T).determinantNorm r g)⁻¹), mul_assoc,
    mul_inv_cancel, mul_one]

include hcont in
private theorem twist_power (r : ℕ) (t : ℂ) (g : GeneralLinear r F.Carrier) :
    (T).determinantComplexPower r (-t) (glTwist c r hc g) = (T).determinantComplexPower r t g := by
  have he : (T).determinantComplexPower r t (glTwist c r hc g) =
      (T).determinantComplexPower r t g⁻¹ := by
    apply Units.ext
    rw [(T).determinantComplexPower_apply, (T).determinantComplexPower_apply,
      twist_norm F c hc hcont, map_inv]
  rw [(T).determinantComplexPower_neg, MonoidHom.inv_apply, he, map_inv, inv_inv]

variable (B : BlockShape n) (π : Blocks.{u,v} F.canonicalTopologicalData B)

private theorem twist_tensor_action (s' : Fin B.length → ℂ) (x : B.parabolic F.Carrier)
    (y : B.reverse.parabolic F.Carrier) (hy : y.val = glTwist c n hc x.val)
    (v : BlockTensor.{u,v} (T) B π) :
    (thetaTensor F c hc hcont B π) (blockTensorRepresentation (T) B
        (twistedBlocks (T) B π (thetaParameter s')) (B.leviProjection F.Carrier x) v) =
      blockTensorRepresentation (T) B.reverse
        (twistedBlocks (T) B.reverse (thetaBlocks F c hc hcont B π) s')
        (B.reverse.leviProjection F.Carrier y) ((thetaTensor F c hc hcont B π) v) := by
  let := (T).topology
  let A (i : Fin B.length) : Module.End ℂ (π i) :=
    (twistedBlocks (T) B π (thetaParameter s') i).representation (B.leviProjection F.Carrier x i)
  let D (i : Fin B.length) : Module.End ℂ (π i.rev) :=
    (twistedBlocks (T) B.reverse (thetaBlocks F c hc hcont B π) s' i).representation
      (B.reverse.leviProjection F.Carrier y i)
  have hD : (fun i : Fin B.length => A i.rev) = D := by
    funext i
    apply LinearMap.ext
    intro w
    let g := B.leviProjection F.Carrier x i.rev
    let h := B.reverse.leviProjection F.Carrier y i
    change ((T).determinantComplexPower (B.size i.rev) (thetaParameter s' i.rev) g : ℂ) •
        (π i.rev).representation g w =
      ((T).determinantComplexPower (B.size i.rev) (s' i) h : ℂ) •
        (π i.rev).representation (glTwist c (B.size i.rev) hc h) w
    have he : h = glTwist c (B.size i.rev) hc g := twist_leviProjection F c hc B x y hy i
    have hs : thetaParameter s' i.rev = -s' i := by
      change -s' i.rev.rev = -s' i
      rw [Fin.rev_rev]
    rw [he, hs, ← twist_power F c hc hcont _ (-s' i) g, neg_neg, glTwist_glTwist]
  have h := PiTensorProduct.map_reindex A Fin.revPerm v
  change PiTensorProduct.map (fun i : Fin B.length => A i.rev)
    (PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) Fin.revPerm v) = _ at h
  rw [hD] at h
  exact h.symm

/-- The tensor reversal intertwines the embedded inducing representations of `π[θ(s')]` and of
`θ(π)[s']` along the pinned twist of the block diagonal subgroups. -/
def leviTensorTwist (s' : Fin B.length → ℂ) :
    letI := (T).topology
    letI := isTopologicalRing (T)
    (embeddedInducing (T) B π (thetaParameter s')).representation.IntertwiningMap
      ((embeddedInducing (T) B.reverse (thetaBlocks F c hc hcont B π) s').representation.comp
        (leviTwist F c hc B)) :=
  letI := (T).topology
  letI := isTopologicalRing (T)
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (thetaTensor F c hc hcont B π).toLinearMap
    fun m v => twist_tensor_action F c hc hcont B π s' (B.leviAsParabolic F.Carrier m)
      (B.reverse.leviAsParabolic F.Carrier (leviTwist F c hc B m)) rfl v

theorem reindex_heq_of_eq {ι : Type*} (s : ι → Type*) [∀ i, AddCommMonoid (s i)]
    [∀ i, Module ℂ (s i)] {e₁ e₂ : ι ≃ ι} (h : e₁ = e₂) (x : PiTensorProduct ℂ s) :
    HEq (PiTensorProduct.reindex ℂ s e₁ x) (PiTensorProduct.reindex ℂ s e₂ x) := by
  subst h
  rfl

theorem blockTensorCast_heq {B D : BlockShape n} (h : B = D) {ρ : Blocks.{u,v} T B}
    {τ : Blocks.{u,v} T D} (hρ : HEq ρ τ) (x : BlockTensor T B ρ) :
    HEq (blockTensorCast T h hρ x) x := by
  subst h
  obtain rfl := eq_of_heq hρ
  rfl

/-- Reordering by `θ(σ)` after the tensor reversal is the tensor reversal after reordering
by `σ`, up to the cast of the shape. -/
theorem thetaTensor_reindex (σ : Equiv.Perm (Fin B.length)) (X : BlockTensor T B π) :
    PiTensorProduct.reindex ℂ (fun i => (thetaBlocks F c hc hcont B π i : Type v)) (thetaWeyl σ)
        (thetaTensor F c hc hcont B π X) =
      blockTensorCast T (permutedShape_reverse_thetaWeyl B σ).symm
        (permutedBlocks_thetaBlocks_heq F c hc hcont B π σ).symm
        (thetaTensor F c hc hcont (permutedShape B σ) (permutedBlocks σ π)
          (PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) σ X)) := by
  have hperm : Fin.revPerm.trans (thetaWeyl σ) = σ.trans Fin.revPerm := by
    refine Equiv.ext fun i => ?_
    change (σ i.rev.rev).rev = (σ i).rev
    rw [Fin.rev_rev]
  apply eq_of_heq
  have e1 : HEq (PiTensorProduct.reindex ℂ (fun i => (thetaBlocks F c hc hcont B π i : Type v))
      (thetaWeyl σ) (thetaTensor F c hc hcont B π X))
      (PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) (Fin.revPerm.trans (thetaWeyl σ)) X) :=
    heq_of_eq (PiTensorProduct.reindex_reindex (R := ℂ) (s := fun i => (π i : Type v))
      Fin.revPerm (thetaWeyl σ) X)
  have e2 : HEq (thetaTensor F c hc hcont (permutedShape B σ) (permutedBlocks σ π)
          (PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) σ X))
      (PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) (σ.trans Fin.revPerm) X) :=
    heq_of_eq (PiTensorProduct.reindex_reindex _ _ X)
  exact e1.trans ((reindex_heq_of_eq _ hperm X).trans
    (e2.symm.trans (blockTensorCast_heq F _ _ _).symm))

theorem thetaTensor_reindex_symm (σ : Equiv.Perm (Fin B.length))
    (Y : BlockTensor T (permutedShape B σ) (permutedBlocks σ π)) :
    thetaTensor F c hc hcont B π ((PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) σ).symm Y) =
      (PiTensorProduct.reindex ℂ (fun i => (thetaBlocks F c hc hcont B π i : Type v))
        (thetaWeyl σ)).symm
        (blockTensorCast T (permutedShape_reverse_thetaWeyl B σ).symm
          (permutedBlocks_thetaBlocks_heq F c hc hcont B π σ).symm
          (thetaTensor F c hc hcont (permutedShape B σ) (permutedBlocks σ π) Y)) := by
  refine (LinearEquiv.eq_symm_apply _).mpr ((thetaTensor_reindex F c hc hcont B π σ _).trans ?_)
  exact congrArg _ (congrArg _ (LinearEquiv.apply_symm_apply _ Y))

end TwistedIntegrationData

/-- Change of variables in a weak integral along a measure-preserving equivalence. -/
theorem hasIntegral_of_measurePreserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {G : Type*} [Group G] [TopologicalSpace G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {μ : MeasureTheory.Measure X} {ν : MeasureTheory.Measure Y}
    (e : X ≃ᵐ Y) (he : MeasureTheory.MeasurePreserving e μ ν) {h : X → V} {k : Y → V} {v : V}
    (hh : SmoothWeakIntegral.HasIntegral ρ μ h v) (hk : ∀ x, k (e x) = h x) :
    SmoothWeakIntegral.HasIntegral ρ ν k v := by
  intro ℓ
  obtain ⟨hi, hv⟩ := hh ℓ
  have hcomp : (fun x => ℓ.val (h x)) = (fun y => ℓ.val (k y)) ∘ e :=
    funext fun x => by simp only [Function.comp_apply, hk]
  rw [hcomp] at hi hv
  exact ⟨(he.integrable_comp_emb e.measurableEmbedding).mp hi,
    (he.integral_comp' (fun y => ℓ.val (k y))).symm.trans hv⟩

/-- The pinned twist carries the intertwining integral for `σ` at `θ(s')` to that for `θ(σ)`
at `s'`. -/
theorem integralTransport (hM : PinnedMeasureStatement.{u,z}) : IntegralTransport.{u,v,z} := by
  intro p _ F K _ _ c hc hcont ψ ν n B π σ s' M hint
  let := F.canonicalTopologicalData.topology
  let := isTopologicalRing F.canonicalTopologicalData
  let := F.canonicalTopologicalData.fieldT2
  let := F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
  let := F.canonicalTopologicalData.generalLinearNonarchimedean n
  let := F.canonicalTopologicalData.generalLinearTopologicalGroup n
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have : BorelSpace F.Carrier := ⟨rfl⟩
  obtain ⟨hmap, e, he_mk, he_meas⟩ := hM F c hc hcont B σ
  let : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
  have : BorelSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩
  let : MeasurableSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.reverse.unipotentSubgroup F.Carrier)
      (targetRadical F B.reverse (thetaWeyl (n := B.length) σ))) :=
    borel _
  have : BorelSpace (Plancherel.StandardIntertwining.QuotientSpace
    (U := B.reverse.unipotentSubgroup F.Carrier)
      (targetRadical F B.reverse (thetaWeyl (n := B.length) σ))) :=
    ⟨rfl⟩
  have hpres := he_meas ν.val.measure
  unfold IsIntertwiningIntegral
  intro f' g'
  have h1 := hint (sourceMap F c hc hcont B π s' f') (glTwist c n hc g')
  beta_reduce at h1
  have h2 := h1.map_of_comp (leviTwist F c hc B) (continuous_leviTwist F c hc hcont B)
    (leviTensorTwist F c hc hcont B π s')
  beta_reduce
  rw [conjNum_apply, targetMap_eval, (glTwist c n hc).map_mul,
    glTwist_weylRepresentative_reverse, ← thetaTensor_reindex_symm F c hc hcont B π σ]
  refine hasIntegral_of_measurePreserving e.toMeasurableEquiv hpres h2 fun q => ?_
  induction q using Quotient.inductionOn with
  | h x =>
    have hx : glTwist c n hc (x : GeneralLinear n F.Carrier) ∈
        targetRadical F B.reverse (thetaWeyl σ) := by
      have hx' := Subgroup.mem_map_of_mem (glTwist c n hc).toMonoidHom x.property
      rw [hmap] at hx'
      exact hx'
    have hq := he_mk x ⟨_, hx⟩ rfl
    change Plancherel.StandardIntertwining.integrand _ _ _ _ g' (toLeviTwisted f')
        (e (Induction.quotientMap ((B.unipotentSubgroup F.Carrier).subgroupOf
          (targetRadical F B σ)) x)) = _
    rw [hq]
    change inducedEval f' (glTwist c n hc (x : GeneralLinear n F.Carrier) * g') =
      thetaTensor F c hc hcont B π
        (inducedEval (sourceMap F c hc hcont B π s' f')
          ((x : GeneralLinear n F.Carrier) * glTwist c n hc g'))
    rw [sourceMap_eval, LinearEquiv.apply_symm_apply, (glTwist c n hc).map_mul, glTwist_glTwist]

/-- **AGIKMS §3.4, pinned transport of normalized GL values.** -/
theorem pinnedValue : PinnedValueStatement.{u,v,z} := by
  have hM : PinnedMeasureStatement.{u,z} := pinnedMeasure.{u,z}
  have hI : IntegralTransport.{u,v,z} := integralTransport.{u,v,z} hM
  have hF : PinnedFactorsStatement.{u,v,z} := pinnedFactors.{u,v,z}
  exact @pinnedValue_of.{u,v,z} hF hI

end Langlands.Endoscopy.TwistedGL
