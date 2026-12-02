import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.AffineLineEulerPoincareInputs
import Langlands.Correspondence.Laumon.CompletionSwanLaurent
import Langlands.Correspondence.Laumon.InfinityFunctionField
import Langlands.Correspondence.Laumon.PlaceCompletionOfEmbedding
import Langlands.Correspondence.Laumon.LocalTermsProof
import Langlands.Correspondence.Laumon.InfinityEndLisseProof
import Langlands.Correspondence.Laumon.CompletionLisse
import Langlands.Correspondence.Laumon.CohomologySheafRestriction

/-!
# Proof of the Swan conductor at `∞` of the projective line

`infinitySheafSwan` proves `InfinitySheafSwanStatement` (module
`AffineLineEulerPoincareInputs`; Laumon 1987, (2.2.1), with the local monodromy of (2.1.1) and
the Swan conductor `s(V)` of (2.1.2.5)): for a finite field `k`, a prime `ℓ ≠ char k`, a bounded
constructible complex `K` on `P = ℙ¹_k` and `n : ℤ`, the Swan conductor `sw_∞(𝓗ⁿK)` at the
point `∞` of `P` is the Swan conductor of `infinityMonodromy k ℓ (j^*K) n`, where `j : A → P` is
the affine chart.

The proof builds a completion datum at a place of `K(P)^sep` above `∞` whose embedding
`K(P) → k((t))` is `infinityLaurentHom k` (`exists_placeCompletion_of_embedding`). By
`localTermsStatement`, `sw_∞(𝓗ⁿK)` is the completion Swan conductor of this datum on a nonempty
open `U` where `𝓗ⁿK` is lisse, and by `completionSwan_eq_ladicSwan_laurentPoint` it is the Swan
conductor of the monodromy of the pullback of `𝓗ⁿK|_U` to the point `Spec k((t)) → U` of the
datum. That point factors as `Spec k((t)) → Spec (endField k) → A → P`, so the pullback is the
pullback of `infinityEndSheaf k ℓ (j^*K) n` to `Spec k((t))`, whose monodromy is
`infinityMonodromy k ℓ (j^*K) n` (`endCompletionMonodromyEquiv`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale WithZero

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Chart

variable (k : Type u) [Field k]

/-- The projective line `P = ℙ¹_k` is smooth of relative dimension one over `k`. -/
instance fourierDualCompletion_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 (fourierDualCompletion k).hom := by
  change SmoothOfRelativeDimension 1
    ((ProjectiveLine (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)) ≫ 𝟙 _)
  rw [Category.comp_id]
  infer_instance

/-- Over a finite field, the point `∞` of `P` has finite residue field. -/
theorem endProjectivePoint_infinity_mem_finitePoints [Finite k] :
    endProjectivePoint k .infinity ∈ (fourierDualCompletion k).left.finitePoints := by
  rw [endProjectivePoint_infinity]
  exact Scheme.Hom.mem_finitePoints_of_comp_eq_id
    (ProjectiveLine (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
    (ProjectiveLine.infinity (Spec (CommRingCat.of k))) ProjectiveLine.infinity_over _

variable {k}

/-- If an embedding `ι₀ : K(P)_Q → k((t))` of a decomposition field restricts to
`infinityLaurentHom k` on `K(P)`, then the composite `Spec k((t)) → Spec K(P) → P` induced by
that restriction and the generic point of `P` equals the completion map of the end field, followed
by the punctured end at `∞` and the affine chart. -/
theorem specMap_comp_fromSpecStalk_genericPoint_infinity
    {W : (fourierDualCompletion k).left.Opens} [Nonempty W]
    {Q : Ideal (integralClosure Γ((fourierDualCompletion k).left, W)
      (SeparableClosure (fourierDualCompletion k).left.functionField))}
    (ι₀ : placeDecompositionField (fourierDualCompletion k).left W Q →+* LaurentSeries k)
    (hj : ∀ a : (fourierDualCompletion k).left.functionField,
      ι₀ (algebraMap _ (placeDecompositionField (fourierDualCompletion k).left W Q) a) =
        infinityLaurentHom k a) :
    Spec.map (CommRingCat.ofHom (ι₀.comp (algebraMap (fourierDualCompletion k).left.functionField
        (placeDecompositionField (fourierDualCompletion k).left W Q)))) ≫
        (fourierDualCompletion k).left.fromSpecStalk (genericPoint _) =
      endCompletionMap k ≫ puncturedEndToLine k .infinity ≫ (fourierDualChart k).left := by
  have h : CommRingCat.ofHom (ι₀.comp (algebraMap (fourierDualCompletion k).left.functionField
      (placeDecompositionField (fourierDualCompletion k).left W Q))) =
      CommRingCat.ofHom (infinityFunctionFieldHom k) ≫
        CommRingCat.ofHom (algebraMap (endField k) (LaurentSeries k)) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext hj
  have h' : Spec.map (CommRingCat.ofHom (ι₀.comp (algebraMap
      (fourierDualCompletion k).left.functionField
        (placeDecompositionField (fourierDualCompletion k).left W Q)))) =
      endCompletionMap k ≫ Spec.map (CommRingCat.ofHom (infinityFunctionFieldHom k)) := by
    unfold endCompletionMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map h
  refine (congrArg (· ≫ (fourierDualCompletion k).left.fromSpecStalk (genericPoint _)) h').trans ?_
  change (endCompletionMap k ≫ Spec.map (CommRingCat.ofHom (infinityFunctionFieldHom k))) ≫
      (ProjectiveLine (Spec (CommRingCat.of k))).fromSpecStalk (genericPoint _) = _
  rw [Category.assoc, specMap_infinityFunctionFieldHom]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- For a point `m : Spec k((t)) → U` of an open `U` of `P` which, followed by the inclusion of
`U`, is the completion of the end field followed by the punctured end at `∞` and the affine chart
`j : A → P`, the pullback along `m` of the restriction to `U` of `𝓗ⁿK` is the pullback to
`Spec k((t))` of `infinityEndSheaf k ℓ (j^*K) n`. -/
def infinityLaurentPullbackIso [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (K : Dᵇc((fourierDualCompletion k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ)
    (U : (fourierDualCompletion k).left.Opens) (m : Spec (.of (LaurentSeries k)) ⟶ U)
    (hm : m ≫ U.ι = endCompletionMap k ≫ puncturedEndToLine k .infinity ≫
      (fourierDualChart k).left) :
    (m)^*ᵃ[ℓ].obj ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ (fourierDualCompletion k).left K n)) ≅
      (endCompletionMap k)^*ᵃ[ℓ].obj (infinityEndSheaf k ℓ
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierDualChart k)).obj K) n) :=
  ((adicUpperStarComp ℓ m U.ι).app _).symm ≪≫ (adicUpperStarCongr ℓ hm).app _ ≪≫
    (adicUpperStarComp ℓ (endCompletionMap k) _).app _ ≪≫
    (endCompletionMap k)^*ᵃ[ℓ].mapIso ((adicUpperStarComp ℓ _ _).app _ ≪≫
      (puncturedEndToLine k .infinity)^*ᵃ[ℓ].mapIso
        (curveCohomologySheafUpperStarIso ℓ (fourierDualChart k) K n))

end Chart

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The Swan conductor at `∞` of the projective line** (`InfinitySheafSwanStatement`). -/
theorem infinitySheafSwan : InfinitySheafSwanStatement.{u} := by
  intro k _ _ ℓ _ _ K n
  rw [← (show endProjectivePoint k .infinity = fourierDualInfinity k from
    endProjectivePoint_infinity k)]
  have hfin := endProjectivePoint_infinity_mem_finitePoints k
  obtain ⟨W, hW, hinf, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := (fourierDualCompletion k).left) (U := ⊤) (x := endProjectivePoint k .infinity) trivial
  have : Nonempty W := ⟨⟨_, hinf⟩⟩
  have : IsDedekindDomain Γ((fourierDualCompletion k).left, W) :=
    isDedekindDomain_of_smoothOfRelativeDimension_one (fourierDualCompletion k) hW
  have hp := primeIdealOf_ne_bot_of_smoothOfRelativeDimension_one (fourierDualCompletion k)
    hfin hW hinf
  have := functionField_isFractionRing_of_isAffineOpen (fourierDualCompletion k).left W hW
  have := hW.isMaximal_primeIdealOf ⟨_, hfin⟩ hinf
  have hker : RingHom.ker (algebraMap Γ((fourierDualCompletion k).left, W)
      (integralClosure Γ((fourierDualCompletion k).left, W)
        (SeparableClosure (fourierDualCompletion k).left.functionField))) ≤
        (hW.primeIdealOf ⟨_, hinf⟩).asIdeal := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have h1 : algebraMap Γ((fourierDualCompletion k).left, W)
        (SeparableClosure (fourierDualCompletion k).left.functionField) x = 0 := by
      rw [IsScalarTower.algebraMap_apply Γ((fourierDualCompletion k).left, W)
        (integralClosure Γ((fourierDualCompletion k).left, W)
          (SeparableClosure (fourierDualCompletion k).left.functionField)), hx, map_zero]
    rw [IsScalarTower.algebraMap_apply Γ((fourierDualCompletion k).left, W)
      (fourierDualCompletion k).left.functionField, map_eq_zero_iff _
      (algebraMap (fourierDualCompletion k).left.functionField
        (SeparableClosure (fourierDualCompletion k).left.functionField)).injective,
      map_eq_zero_iff _ (IsFractionRing.injective Γ((fourierDualCompletion k).left, W)
        (fourierDualCompletion k).left.functionField)] at h1
    rw [h1]
    exact Ideal.zero_mem _
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosure Γ((fourierDualCompletion k).left, W)
      (SeparableClosure (fourierDualCompletion k).left.functionField)) _ hker
  have := hQmax.isPrime
  let j : (fourierDualCompletion k).left.functionField →+* LaurentSeries k := infinityLaurentHom k
  have hd : DenseRange j := denseRange_infinityLaurentHom k
  have hval : ∀ r : Γ((fourierDualCompletion k).left, W),
      Valued.v (j (algebraMap _ (fourierDualCompletion k).left.functionField r)) ≤ (1 : ℤᵐ⁰) ∧
        (Valued.v (j (algebraMap _ (fourierDualCompletion k).left.functionField r)) <
          (1 : ℤᵐ⁰) ↔ r ∈ (hW.primeIdealOf ⟨_, hinf⟩).asIdeal) :=
    @valued_v_infinityLaurentHom_section k _ W ⟨⟨_, hinf⟩⟩ hW hinf
  obtain ⟨ι₀, ι, φ, hd₀, hι, hφ, hint, hj⟩ := exists_placeCompletion_of_embedding
    (R := Γ((fourierDualCompletion k).left, W)) (K := (fourierDualCompletion k).left.functionField)
    (Ω := SeparableClosure (fourierDualCompletion k).left.functionField) _ hp j hd hval Q hQ
  let D : PlaceCompletionDatum (fourierDualCompletion k).left W Q :=
    ⟨k, ι₀, ι, φ, hd₀, hι, hφ, hint⟩
  let c : PointCompletionChoice (fourierDualCompletion k).left (endProjectivePoint k .infinity) :=
    ⟨W, hW, hinf, Q, hQmax, hQ, D⟩
  obtain ⟨-, hK, hpt⟩ := localTermsStatement k ℓ (fourierDualCompletion k)
  obtain ⟨-, -, -, -, hex, hsw, -, -⟩ := hK K
  obtain ⟨U, hUne, hU⟩ := hex n
  have := hUne
  have hm : D.laurentPoint U ≫ U.ι = endCompletionMap k ≫ puncturedEndToLine k .infinity ≫
      (fourierDualChart k).left :=
    (D.laurentPoint_ι U).trans (specMap_comp_fromSpecStalk_genericPoint_infinity ι₀ hj)
  refine ((hsw n U hU _).trans ((hpt U ⟨_, hU⟩ _ hfin).2 c)).trans ?_
  rw [completionSwan_eq_ladicSwan_laurentPoint, infinityMonodromy, dite_eq_left (infinityEndLisse k ℓ _ n),
    ladicSwan_eq_of_equiv _ (endCompletionMonodromyEquiv k ℓ _)]
  exact ladicSwan_eq_of_equiv _ (FiniteRepresentation.equivOfIso
    ((fieldMonodromyFunctor ℓ (LaurentSeries k) (SeparableClosure (LaurentSeries k))).mapIso
      (ObjectProperty.isoMk _ (infinityLaurentPullbackIso ℓ K n U (D.laurentPoint U) hm))))

end Langlands.Henniart.Laumon
