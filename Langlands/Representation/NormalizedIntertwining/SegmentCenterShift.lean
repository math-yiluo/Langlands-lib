import Langlands.Representation.NormalizedIntertwining.AffineRestriction
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry
import Langlands.Representation.Plancherel.StandardIntertwiningAmbientTwist
import Langlands.Representation.Unramified.UnramifiedTwistHecke

/-!
# A common determinant twist of the inducing parameters

A common shift of the block parameters is an ambient determinant twist.
Its equivalence acts by multiplication by the ambient character on the
induced functions and preserves their compact restrictions.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B}

private theorem parabolicTwist_const (c : ℂ) (q : B.parabolic F.Carrier) :
    parabolicTwist T B (fun _ => c) q = T.determinantComplexPower N c q.val := by
  change (∏ i, T.determinantComplexPower (B.size i) c (B.leviProjection F.Carrier q i)) = _
  simp only [T.determinantComplexPower_def]
  exact (Unramified.UnramifiedTwistHecke.determinantUnramifiedCharacter_parabolic T B _ q).symm

private theorem determinantComplexPower_eq_one_of_mem_K (c : ℂ)
    {g : GeneralLinear N F.Carrier} (hg : g ∈ maximalCompact T N) :
    T.determinantComplexPower N c g = 1 := by
  apply Units.ext
  rw [T.determinantComplexPower_apply, determinantNorm_eq_one_of_mem_integralSubgroup g hg]
  simp

private theorem inducedEval_extendParameter_add_const (s : Fin B.length → ℂ) (c : ℂ)
    (f : induced T B π s) (g : GeneralLinear N F.Carrier) :
    inducedEval (extendParameter f (fun i => s i + c)) g =
      (T.determinantComplexPower N c g : ℂ) • inducedEval f g := by
  have h : (fun i => s i + c - s i) = (fun _ => c) := by
    funext i
    abel
  rw [inducedEval_extendParameter, h]
  obtain ⟨q, hq, k, hk, rfl⟩ := exists_parabolic_mul_maximalCompact T B g
  rw [show q = (⟨q, hq⟩ : B.parabolic F.Carrier).val from rfl, iwasawaTwist_mul _ _ hk,
    parabolicTwist_const, map_mul, determinantComplexPower_eq_one_of_mem_K c hk, mul_one]

/-- The linear comparison between two parameters differing by a common shift. -/
def centerShiftLinearEquiv (s : Fin B.length → ℂ) (c : ℂ) :
    induced T B π s ≃ₗ[ℂ] induced T B π (fun i => s i + c) :=
  extendParameterEquiv π s (fun i => s i + c)

set_option maxHeartbeats 600000 in
/-- Shifting every inducing parameter by `c` is the twist of the induced
representation by the ambient character `|det|^c`. -/
def inducedCenterShiftEquiv (s : Fin B.length → ℂ) (c : ℂ) :
    letI := T.topology
    (twist (T.determinantComplexPower N c) (induced T B π s).representation).Equiv
      (induced T B π (fun i => s i + c)).representation := by
  let := T.topology
  refine Representation.Equiv.mk (centerShiftLinearEquiv (π := π) s c) fun g => ?_
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change inducedEval (extendParameter ((T.determinantComplexPower N c g : ℂ) •
      (induced T B π s).representation g f) (fun i => s i + c)) x =
    inducedEval (extendParameter f (fun i => s i + c)) (x * g)
  rw [inducedEval_extendParameter_add_const, inducedEval_extendParameter_add_const, map_mul,
    Units.val_mul, mul_smul]
  rfl

theorem inducedEval_centerShift (s : Fin B.length → ℂ) (c : ℂ)
    (f : induced T B π s) (g : GeneralLinear N F.Carrier) :
    letI := T.topology
    inducedEval (inducedCenterShiftEquiv (π := π) s c f) g =
      (T.determinantComplexPower N c g : ℂ) • inducedEval f g :=
  inducedEval_extendParameter_add_const s c f g

/-- The shift equivalence induces the identity on the common compact chart. -/
theorem compactRestriction_centerShift (s : Fin B.length → ℂ) (c : ℂ)
    (f : induced T B π s) :
    letI := T.topology
    compactRestriction (inducedCenterShiftEquiv (π := π) s c f) = compactRestriction f :=
  compactRestriction_extendParameter f _

variable {B' : BlockShape N} {π' : Blocks.{uF, uV} T B'}

/-- Transport an intertwiner by the same shift of all its source and target
parameters. -/
def centerShiftMap {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} (c : ℂ)
    (A : InducedMap T B π s π' s') :
    InducedMap T B π (fun i => s i + c) π' (fun i => s' i + c) :=
  letI := T.topology
  let E := inducedCenterShiftEquiv (π := π) s c
  let E' := inducedCenterShiftEquiv (π := π') s' c
  E'.toIntertwiningMap.comp
    ((twistIntertwining (T.determinantComplexPower N c) A).comp E.symm.toIntertwiningMap)

theorem centerShiftMap_apply {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} (c : ℂ)
    (A : InducedMap T B π s π' s') (f : induced T B π s) :
    letI := T.topology
    centerShiftMap c A (inducedCenterShiftEquiv (π := π) s c f) =
      inducedCenterShiftEquiv (π := π') s' c (A f) := by
  let := T.topology
  let E := inducedCenterShiftEquiv (π := π) s c
  let E' := inducedCenterShiftEquiv (π := π') s' c
  change E' (A (E.symm (E f))) = E' (A f)
  rw [E.symm_apply_apply]

private abbrev embeddedBlockAction (s : Fin B.length → ℂ) :
    Representation ℂ (B.leviSubgroup F.Carrier) (BlockTensor T B π) :=
    letI := T.topology
    (B.blockTensor (fun i => (twistedBlocks T B π s i).representation)).comp
      ((B.leviProjection F.Carrier).comp (B.leviAsParabolic F.Carrier))

set_option maxHeartbeats 600000 in
private theorem embeddedBlockAction_add_const (s : Fin B.length → ℂ) (c : ℂ) :
    embeddedBlockAction (π := π) (fun i => s i + c) =
      twist ((T.determinantComplexPower N c).comp (B.leviSubgroup F.Carrier).subtype)
        (embeddedBlockAction (π := π) s) := by
  let := T.topology
  apply MonoidHom.ext
  intro m
  let q := B.leviAsParabolic F.Carrier m
  change B.blockTensor (fun i => (twistedBlocks T B π (fun j => s j + c) i).representation)
      (B.leviProjection F.Carrier q) =
    (T.determinantComplexPower N c q.val : ℂ) •
      B.blockTensor (fun i => (twistedBlocks T B π s i).representation)
        (B.leviProjection F.Carrier q)
  rw [blockTensor_twistedBlocks, blockTensor_twistedBlocks]
  have h := congrArg (fun z : ℂˣ => (z : ℂ)) (parabolicTwist_const (T := T) c q)
  change ((∏ i, T.determinantComplexPower (B.size i) c (B.leviProjection F.Carrier q i) : ℂˣ) :
    ℂ) = _ at h
  rw [Units.coe_prod] at h
  simp only [T.determinantComplexPower_add, MonoidHom.mul_apply, Units.val_mul,
    Finset.prod_mul_distrib]
  rw [h]
  let a : ℂ := ∏ i, (T.determinantComplexPower (B.size i) (s i)
    (B.leviProjection F.Carrier q i) : ℂ)
  let b : ℂ := T.determinantComplexPower N c q.val
  let M : Module.End ℂ (BlockTensor T B π) :=
    blockTensorRepresentation T B π (B.leviProjection F.Carrier q)
  change (a * b) • M = b • a • M
  rw [smul_smul, mul_comm b a]

/-- A common center shift of the inducing parameters leaves the smooth weak
integral relation on the inducing tensor unchanged. -/
theorem hasIntegral_embeddedInducing_add_const_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Fin B.length → ℂ) (c : ℂ)
    {f : X → BlockTensor T B π} {v : BlockTensor T B π} :
    letI := T.topology
    letI := isTopologicalRing T
    SmoothWeakIntegral.HasIntegral (embeddedInducing T B π (fun i => s i + c)).representation
        μ f v ↔
      SmoothWeakIntegral.HasIntegral (embeddedInducing T B π s).representation μ f v := by
  let := T.topology
  let := isTopologicalRing T
  let χ := (T.determinantComplexPower N c).comp (B.leviSubgroup F.Carrier).subtype
  have hopen : IsOpen (χ.ker : Set (B.leviSubgroup F.Carrier)) :=
    (T.isOpen_ker_determinantComplexPower N c).preimage continuous_subtype_val
  change SmoothWeakIntegral.HasIntegral (embeddedBlockAction (π := π) (fun i => s i + c))
      μ f v ↔ SmoothWeakIntegral.HasIntegral (embeddedBlockAction (π := π) s) μ f v
  rw [embeddedBlockAction_add_const]
  exact SmoothWeakIntegral.hasIntegral_twist_iff (embeddedBlockAction (π := π) s) μ χ hopen

set_option maxHeartbeats 600000 in
private theorem determinantComplexPower_eq_one_of_mem_targetRadical
    (σ : Equiv.Perm (Fin B.length)) (c : ℂ) {g : GeneralLinear N F.Carrier}
    (hg : g ∈ targetRadical F B σ) : T.determinantComplexPower N c g = 1 := by
  obtain ⟨u, hu, heq⟩ := hg
  have hu' : T.determinantComplexPower N c u = 1 := by
    rw [T.determinantComplexPower_def, T.determinantUnramifiedCharacter_apply,
      (permutedShape B σ).determinant_eq_one_of_mem_unipotentSubgroup hu,
      Units.val_one, T.ord_one, zpow_zero]
  let w := weylRepresentative (F := F) B σ
  change w⁻¹ * u * (w⁻¹)⁻¹ = g at heq
  rw [inv_inv] at heq
  rw [← heq, map_mul, map_mul, hu', mul_one, map_inv, inv_mul_cancel]

set_option maxHeartbeats 1500000 in
/-- The weak integral for a block permutation is equivariant under
multiplying its input and output functions by the ambient character. -/
theorem IsIntertwiningIntegral.centerShift [MeasurableSpace F.Carrier]
    {μ : Measure F.Carrier} {σ : Equiv.Perm (Fin B.length)} {s : Fin B.length → ℂ}
    {A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) (c : ℂ) :
    IsIntertwiningIntegral μ σ π (fun i => s i + c) (centerShiftMap c A) := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let U' := targetRadical F B σ
  let _ : MeasurableSpace (StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) U') := borel _
  let χ := T.determinantComplexPower N c
  let E := inducedCenterShiftEquiv (π := π) s c
  intro f'
  obtain ⟨f, rfl⟩ := E.surjective f'
  intro g
  let hU := B.isClosed_unipotentSubgroup F.Carrier
  let invMeasure := inversionMeasure T B μ σ
  let reindex : BlockTensor T (permutedShape B σ) (permutedBlocks σ π) ≃ₗ[ℂ] BlockTensor T B π :=
    (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm
  let w := weylRepresentative (F := F) B σ
  have hresult : reindex (inducedEval (centerShiftMap c A (E f)) (w * g)) =
      (χ g : ℂ) • reindex (inducedEval (A f) (w * g)) := by
    rw [centerShiftMap_apply, inducedEval_centerShift, map_mul,
      determinantComplexPower_eq_one_of_mem_K c (weylRepresentative_mem_maximalCompact T B σ),
      one_mul]
    exact reindex.map_smul _ _
  let integrand : StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier) U' →
      BlockTensor T B π :=
    StandardIntertwining.integrand B.generalSemidirectDecomposition hU U'
      (embeddedInducing T B π s) g (toLeviTwisted f)
  let shiftedIntegrand :
      StandardIntertwining.QuotientSpace (U := B.unipotentSubgroup F.Carrier) U' →
        BlockTensor T B π :=
    StandardIntertwining.integrand B.generalSemidirectDecomposition hU U'
      (embeddedInducing T B π (fun i => s i + c)) g (toLeviTwisted (E f))
  have hintegrand : shiftedIntegrand = (χ g : ℂ) • integrand := by
    funext q
    induction q using Quotient.inductionOn with
    | h u =>
      simp only [shiftedIntegrand, integrand, StandardIntertwining.integrand_mk]
      change inducedEval (E f) (u.val * g) = (χ g : ℂ) • inducedEval f (u.val * g)
      rw [inducedEval_centerShift, map_mul,
        determinantComplexPower_eq_one_of_mem_targetRadical σ c u.property, one_mul]
  change SmoothWeakIntegral.HasIntegral (embeddedBlockAction (π := π) (fun i => s i + c))
    invMeasure shiftedIntegrand (reindex (inducedEval (centerShiftMap c A (E f)) (w * g)))
  rw [hintegrand, hresult, embeddedBlockAction_add_const]
  have hopen : IsOpen ((χ.comp (B.leviSubgroup F.Carrier).subtype).ker :
      Set (B.leviSubgroup F.Carrier)) :=
    (T.isOpen_ker_determinantComplexPower N c).preimage continuous_subtype_val
  exact (SmoothWeakIntegral.hasIntegral_twist_iff (embeddedBlockAction (π := π) s) invMeasure
    (χ.comp (B.leviSubgroup F.Carrier).subtype) hopen).mpr ((hA f g).smul (χ g : ℂ))

section Presentation

variable {σ : Equiv.Perm (Fin B.length)}

/-- Shift the source and target of a permutation intertwiner to the specified parameter. -/
private def shiftPermutationMap (c : ℂ) {s t : Fin B.length → ℂ}
    (h : (fun i => s i + c) = t)
    (A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)) :
    InducedMap T B π t (permutedBlocks σ π) (permutedParameter σ t) := by
  subst t
  exact centerShiftMap c A

private theorem shiftPermutationMap_smul (c z : ℂ) {s t : Fin B.length → ℂ}
    (h : (fun i => s i + c) = t)
    (A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)) :
    shiftPermutationMap c h (z • A) = z • shiftPermutationMap c h A := by
  let := T.topology
  subst t
  change centerShiftMap c (z • A) = z • centerShiftMap c A
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change centerShiftMap c (z • A) f = (z • centerShiftMap c A) f
  obtain ⟨f, rfl⟩ := (inducedCenterShiftEquiv (π := π) s c).surjective f
  change centerShiftMap c (z • A) (inducedCenterShiftEquiv s c f) =
    (z • centerShiftMap c A) (inducedCenterShiftEquiv s c f)
  rw [Representation.IntertwiningMap.smul_apply, centerShiftMap_apply, centerShiftMap_apply,
    Representation.IntertwiningMap.smul_apply, map_smul]

private theorem shiftPermutationMap_chart (c : ℂ) {s t : Fin B.length → ℂ}
    (h : (fun i => s i + c) = t)
    (A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s))
    (a : CompactChart T B π →ₗ[ℂ] CompactChart T (permutedShape B σ) (permutedBlocks σ π))
    (ha : ∀ f, compactRestriction (A f) = a (compactRestriction f)) (f : induced T B π t) :
    compactRestriction (shiftPermutationMap c h A f) = a (compactRestriction f) := by
  subst t
  obtain ⟨f, rfl⟩ := (inducedCenterShiftEquiv (π := π) s c).surjective f
  change compactRestriction (centerShiftMap c A (inducedCenterShiftEquiv s c f)) =
    a (compactRestriction (inducedCenterShiftEquiv s c f))
  rw [centerShiftMap_apply, compactRestriction_centerShift, compactRestriction_centerShift, ha]

private def shiftBack (c : ℂ) (t : Fin B.length → ℂ) : Fin B.length → ℂ :=
  fun i => t i - c

private theorem shiftBack_add (c : ℂ) (t : Fin B.length → ℂ) :
    (fun i => shiftBack (B := B) c t i + c) = t := by
  funext i
  exact sub_add_cancel (t i) c

private def shiftMatrix (i j : Fin B.length) : ℤ := if i = j then 1 else 0

private theorem shiftBack_affine (c : ℂ) (t : Fin B.length → ℂ) :
    shiftBack (B := B) c t = fun i => -c + ∑ j, (shiftMatrix i j : ℂ) * t j := by
  funext i
  simp [shiftBack, shiftMatrix, Int.cast_ite, ite_mul, sub_eq_neg_add]

private def RationalFamily.pullShift
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) (c : ℂ) :
    RationalFamily π (permutedBlocks σ π) (fun t => shiftBack c t)
      (fun t => permutedParameter σ (shiftBack c t)) :=
  P.affineRestrict (shiftBack c) (fun _ => -c) shiftMatrix (shiftBack_affine c) (by
    obtain ⟨t, ht⟩ := P.den_ne_zero
    refine ⟨fun i => t i + c, ?_⟩
    change P.denAt (shiftBack c (fun i => t i + c)) ≠ 0
    rw [show shiftBack c (fun i => t i + c) = t by
      funext i
      exact add_sub_cancel_right (t i) c]
    exact ht)

/-- Shift a full rational presentation by `c`. The chart numerator and denominator
are pulled back along `t ↦ t − c`, and each intertwining numerator is shifted by `c`. -/
def RationalFamily.centerShift
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) (c : ℂ) :
    RationalFamily π (permutedBlocks σ π) id (permutedParameter σ) where
  den := (P.pullShift c).den
  den_ne_zero := (P.pullShift c).den_ne_zero
  chartNumerator := (P.pullShift c).chartNumerator
  chartNumerator_polynomial := (P.pullShift c).chartNumerator_polynomial
  num t := shiftPermutationMap c (shiftBack_add c t) (P.num (shiftBack c t))
  chart t f := shiftPermutationMap_chart c (shiftBack_add c t)
    (P.num (shiftBack c t)) _ ((P.pullShift c).chart t) f

theorem RationalFamily.centerShift_denAt
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) (c : ℂ)
    (t : Fin B.length → ℂ) :
    (P.centerShift c).denAt t = P.denAt (shiftBack c t) := by
  change (P.pullShift c).denAt t = _
  exact P.denAt_affineRestrict _ _ _ (shiftBack_affine c) _ t

theorem RationalFamily.centerShift_value
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)) (c : ℂ)
    (s : Fin B.length → ℂ) :
    (P.centerShift c).value (fun i => s i + c) = centerShiftMap c (P.value s) := by
  let := T.topology
  let t : Fin B.length → ℂ := fun i => s i + c
  have h : shiftBack c t = s := by
    funext i
    exact add_sub_cancel_right (s i) c
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change (P.centerShift c).value t f = centerShiftMap c (P.value s) f
  obtain ⟨f, rfl⟩ := (inducedCenterShiftEquiv (π := π) s c).surjective f
  apply compactRestriction_injective (permutedParameter σ t)
  have he := centerShiftMap_apply (π := π) (π' := permutedBlocks σ π) c (P.value s) f
  have hc := (congrArg (fun g => compactRestriction g) he).trans
    (compactRestriction_centerShift (permutedParameter σ s) c (P.value s f))
  refine Eq.trans ?_ hc.symm
  change compactRestriction (((P.centerShift c).denAt t)⁻¹ • (P.centerShift c).num t
    (inducedCenterShiftEquiv s c f)) = compactRestriction ((P.denAt s)⁻¹ • P.num s f)
  rw [map_smul, map_smul, (P.centerShift c).chart, P.chart, compactRestriction_centerShift,
    P.centerShift_denAt, h]
  change _ • (P.pullShift c).chartNumerator (parameterPoint T t) (compactRestriction f) = _
  have hχ : affineCharacterMap T (fun _ => -c) shiftMatrix (parameterPoint T t) =
      parameterPoint T s := by
    rw [affineCharacterMap_parameterPoint, ← shiftBack_affine c t, h]
  change _ • P.chartNumerator (affineCharacterMap T (fun _ => -c) shiftMatrix
    (parameterPoint T t)) (compactRestriction f) = _
  rw [hχ]

theorem IsUnnormalizedPresentation.centerShift [MeasurableSpace F.Carrier]
    {μ : Measure F.Carrier} {P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsUnnormalizedPresentation μ σ π P) (c : ℂ) :
    IsUnnormalizedPresentation μ σ π (P.centerShift c) := by
  obtain ⟨a, ha⟩ := hP
  refine ⟨a, fun t ht => ?_⟩
  have h := shiftBack_add c t
  obtain ⟨hr, hI⟩ := ha (shiftBack c t) (fun ij hij => by
    simpa only [shiftBack, sub_sub_sub_cancel_right] using ht ij hij)
  refine ⟨?_, ?_⟩
  · unfold RationalFamily.IsRegularAt
    rwa [P.centerShift_denAt]
  · have hv : (P.centerShift c).value t =
        shiftPermutationMap c h (P.value (shiftBack c t)) := by
      change ((P.centerShift c).denAt t)⁻¹ • shiftPermutationMap c h (P.num (shiftBack c t)) =
        shiftPermutationMap c h ((P.denAt (shiftBack c t))⁻¹ • P.num (shiftBack c t))
      rw [P.centerShift_denAt, shiftPermutationMap_smul]
    rw [hv]
    generalize shiftBack c t = s at h hI ⊢
    subst t
    exact hI.centerShift c

variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}

/-- A shifted presentation still presents the normalized operator, since the
normalizing factors only involve differences of parameters. -/
theorem IsNormalizedPresentation.centerShift
    {P : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ)}
    (hP : IsNormalizedPresentation F ψ ν σ ρ P) (c : ℂ) :
    IsNormalizedPresentation F ψ ν σ ρ (P.centerShift c) := by
  obtain ⟨L, e, P₀, hL, h₀, h⟩ := hP
  refine ⟨L, e, P₀.centerShift c, hL, ?_, fun t => ?_⟩
  · let := F.canonicalTopologicalData.topology
    let : MeasurableSpace F.Carrier := borel F.Carrier
    exact IsUnnormalizedPresentation.centerShift h₀ c
  · have hn : normalizingNumerator F.canonicalTopologicalData σ L (shiftBack c t) =
        normalizingNumerator F.canonicalTopologicalData σ L t := by
      unfold normalizingNumerator
      apply Finset.prod_congr rfl
      intro ij _
      rw [show 1 + shiftBack c t ij.1 - shiftBack c t ij.2 = 1 + t ij.1 - t ij.2 by
        simp only [shiftBack]
        ring]
    have hd : normalizingDenominator F.canonicalTopologicalData σ L e (shiftBack c t) =
        normalizingDenominator F.canonicalTopologicalData σ L e t := by
      unfold normalizingDenominator
      apply Finset.prod_congr rfl
      intro ij _
      simp only [shiftBack, sub_sub_sub_cancel_right]
    have heq := congrArg (shiftPermutationMap c (shiftBack_add c t)) (h (shiftBack c t))
    simp only [shiftPermutationMap_smul] at heq
    rw [hn, hd] at heq
    rw [P.centerShift_denAt, P₀.centerShift_denAt]
    exact heq

set_option maxHeartbeats 800000 in
/-- The value at the translated parameter is the common character twist of
the value at the original parameter. -/
theorem IsNormalizedValue.centerShift {s : Fin B.length → ℂ}
    {A : InducedMap F.canonicalTopologicalData B ρ s
      (permutedBlocks σ ρ) (permutedParameter σ s)}
    (hA : IsNormalizedValue F ψ ν σ ρ s A) (c : ℂ) :
    IsNormalizedValue F ψ ν σ ρ (fun i => s i + c) (centerShiftMap c A) := by
  obtain ⟨P, hP, hr, rfl⟩ := hA
  refine ⟨P.centerShift c, hP.centerShift c, ?_, (P.centerShift_value c s).symm⟩
  change (P.centerShift c).denAt (fun i => s i + c) ≠ 0
  rw [P.centerShift_denAt, show shiftBack c (fun i => s i + c) = s by
    funext i
    exact add_sub_cancel_right (s i) c]
  exact hr

end Presentation

end Langlands.NormalizedIntertwining
