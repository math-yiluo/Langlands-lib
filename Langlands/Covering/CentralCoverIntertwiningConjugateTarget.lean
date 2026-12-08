import Langlands.Covering.CentralCoverIntertwiningRightLevi
import Langlands.Covering.CentralCoverIntertwiningRadicalInvariance
import Langlands.Covering.CentralCoverConstantTermEvaluation
import Langlands.Global.AdelicIntertwiningConjugateTarget

/-! # Rational target conjugation on the covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint affinePointsTarget_innerIso_hom)

section Radical

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine H.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  (j j' : H ⟶ G) [IsClosedImmersion j.hom.hom.left] [IsClosedImmersion j'.hom.hom.left]
  (hj' : j' = j ≫ (G.innerIso s).hom)
  {k : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E}
  {k' : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j') →* E}

include hj' in
private theorem exists_coverConjugateRadicalIso
    (hH : IsUnipotent H) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hk : IsUnipotentLift π σ _ k) (hk' : IsUnipotentLift π σ _ k') :
    let V := SubgroupFunctor.range j
    let V' := SubgroupFunctor.range j'
    let B := AdelicSubgroupPoints.adelicPoints F G V
    let B' := AdelicSubgroupPoints.adelicPoints F G V'
    let t := innerAdelicPoint F G s
    let b := σ (rationalInnerPoint F G s)
    letI : IsClosed (B : Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
    letI : IsClosed (B' : Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j'
    ∃ α : B ≃ₜ* B',
      (∀ z, (α z).val = t * z.val * t⁻¹) ∧
      (∀ z, α z ∈ AdelicSubgroupPoints.rationalSubgroup F G V' ↔
        z ∈ AdelicSubgroupPoints.rationalSubgroup F G V) ∧
      MeasurePreserving α (AdelicSubgroupPoints.normalizedHaarMeasure F G V)
        (AdelicSubgroupPoints.normalizedHaarMeasure F G V') ∧
      ∀ z, b * k z * b⁻¹ = k' (α z) := by
  intro V V' B B' t b
  let : IsClosed (B : Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : IsClosed (B' : Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j'
  have hV : V = V'.comap (G.innerIso s).hom :=
    SubgroupFunctor.range_eq_comap_of_iso_square (G.innerIso s) (Iso.refl H) (i := j) (i' := j')
      (by simp [hj'])
  obtain ⟨α, ha, hrat, hpres⟩ :=
    AdelicSubgroupPoints.exists_adelicSubgroupIso_of_eq_comap F (G.innerIso s) V' V hV
  have hconj (z : B) : (α z).val = t * z.val * t⁻¹ :=
    (ha z).trans (affinePointsTarget_innerIso_hom F G s z)
  refine ⟨α, hconj, hrat, hpres, fun z => ?_⟩
  have hb : π b = t := hσ (rationalInnerPoint F G s)
  have hc (y : (map F H G j).toMonoidHom.range) :
      (MulAut.conj (π b)).toMonoidHom y.val ∈ B' := by
    change π b * y.val * (π b)⁻¹ ∈ B'
    rw [hb, ← hconj y]
    exact (α y).property
  have hft : LocallyOfFiniteType H.X.hom :=
    IsClosedSubgroup.locallyOfFiniteType (show IsClosedSubgroup j from
      inferInstanceAs (IsClosedImmersion j.hom.hom.left))
  have heq := coverUnipotentConjugation F G H j hH hft E π hπ B' k k' hk.lift hk'.lift b hc z
  refine heq.trans (congrArg k' (Subtype.ext ?_))
  change π b * z.val * (π b)⁻¹ = (α z).val
  rw [hb, hconj]

include hj' in
/-- The covering constant term of a rationally invariant function is unchanged
under conjugating the radical and translating the argument by the rational lift. -/
theorem coverSubgroupConstantTerm_conjugate
    (hH : IsUnipotent H) (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hk : IsUnipotentLift π σ _ k) (hk' : IsUnipotentLift π σ _ k')
    {φ : E → ℂ} (hφ : IsLeftInvariantUnder σ.range φ) (e : E) :
    coverSubgroupConstantTerm j' k' φ (σ (rationalInnerPoint F G s) * e) =
      coverSubgroupConstantTerm j k φ e := by
  let V := SubgroupFunctor.range j
  let V' := SubgroupFunctor.range j'
  let B := AdelicSubgroupPoints.adelicPoints F G V
  let B' := AdelicSubgroupPoints.adelicPoints F G V'
  let : IsClosed (B : Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : IsClosed (B' : Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j'
  let Γ := AdelicSubgroupPoints.rationalSubgroup F G V
  let Γ' := AdelicSubgroupPoints.rationalSubgroup F G V'
  let measure := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V
  let measure' := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V'
  obtain ⟨α, -, hrat, hpres, hconj⟩ := exists_coverConjugateRadicalIso s j j' hj' hH hπ hσ hk hk'
  let τ := LeftCosetSpace.measurableEquivOfMulEquiv α Γ Γ' hrat
  let : (AdelicSubgroupPoints.normalizedHaarMeasure F G V').IsMulLeftInvariant := by
    unfold AdelicSubgroupPoints.normalizedHaarMeasure
    infer_instance
  have hτ : MeasurePreserving τ measure measure' := by
    change MeasurePreserving τ (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V)
      (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V')
    rw [EisensteinConstantTerm.normalizedRationalQuotientHaarMeasure_eq_quotientMeasure,
      EisensteinConstantTerm.normalizedRationalQuotientHaarMeasure_eq_quotientMeasure]
    exact LeftCosetSpace.measurePreserving_discreteQuotientMeasure α Γ Γ' hrat
      (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G V)
      (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G V') _ _ hpres
  let b := σ (rationalInnerPoint F G s)
  let f := coverConstantTermIntegrand j hk hφ e
  let f' := coverConstantTermIntegrand j' hk' hφ (b * e)
  have hcomp : f' ∘ τ = f := by
    funext x
    refine Quotient.inductionOn x (fun y => ?_)
    change f' (τ (LeftCosetSpace.mk Γ y)) = f (LeftCosetSpace.mk Γ y)
    rw [LeftCosetSpace.measurableEquivOfMulEquiv_mk]
    change φ (k' (α y) * (b * e)) = φ (k y * e)
    rw [← hconj y]
    have harg : b * k y * b⁻¹ * (b * e) = b * (k y * e) := by group
    rw [harg, hφ b ⟨rationalInnerPoint F G s, rfl⟩]
  have h₁ : coverSubgroupConstantTerm j k φ e = ∫ x, f x ∂measure := by
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg f (Quotient.out_eq x))
  have h₂ : coverSubgroupConstantTerm j' k' φ (b * e) = ∫ x, f' x ∂measure' := by
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg f' (Quotient.out_eq x))
  rw [h₁, h₂, ← hτ.integral_comp τ.measurableEmbedding f', ← hcomp]
  rfl

end Radical

section Integral

variable {F : Type u} [Field F] [NumberField F]
  {G P U V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}

/-- Covariance of the covering intertwining integral under rational conjugation
of the target radical, with the corresponding left changes of representative
and external argument. -/
theorem coverIntertwiningIntegral_conjugate_target (hK : IsIwasawaCompact p K)
    (j j' : V ⟶ G) [IsClosedImmersion j.hom.hom.left] [IsClosedImmersion j'.hom.hom.left]
    (s w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (hj' : j' = j ≫ (G.innerIso s).hom)
    {k : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E}
    {k' : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j') →* E}
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hV : IsUnipotent V)
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ _ jU) (hk : IsUnipotentLift π σ _ k) (hk' : IsUnipotentLift π σ _ k')
    {φ : E → ℂ} (hφ : ∀ n : parabolicUnipotentImage F p iU, ∀ e : E, φ (jU n * e) = φ e)
    (lam : ComplexCharacterParameter F P) (e : E) :
    intertwiningIntegral hK π σ iU j' k' (s * w) φ lam (σ (rationalInnerPoint F G s) * e) =
      intertwiningIntegral hK π σ iU j k w φ lam e := by
  let V₀ := SubgroupFunctor.range j
  let V₁ := SubgroupFunctor.range j'
  let B := AdelicSubgroupPoints.adelicPoints F G V₀
  let B' := AdelicSubgroupPoints.adelicPoints F G V₁
  let : IsClosed (B : Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : IsClosed (B' : Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j'
  obtain ⟨α, hconj, hrat, hpres, hLift⟩ := exists_coverConjugateRadicalIso s j j' hj' hV hπ hσ hk hk'
  let t := innerAdelicPoint F G s
  let wA := innerAdelicPoint F G w
  let wB := innerAdelicPoint F G (s * w)
  have hw : wB = t * wA := G.constantPoint_mul s w _
  let Γ := intertwiningRationalSubgroup F p iU j wA
  let Γ' := intertwiningRationalSubgroup F p iU j' wB
  have hstab (y : B) : α y ∈ Γ' ↔ y ∈ Γ := by
    change α y ∈ intertwiningRationalSubgroup F p iU j' wB ↔
      y ∈ intertwiningRationalSubgroup F p iU j wA
    rw [mem_intertwiningRationalSubgroup_iff, mem_intertwiningRationalSubgroup_iff, hrat y, hconj, hw]
    rw [show (t * wA)⁻¹ * (t * y.val * t⁻¹) * (t * wA) = wA⁻¹ * y.val * wA by group]
  let τ := LeftCosetSpace.measurableEquivOfMulEquiv α Γ Γ' hstab
  let : (AdelicSubgroupPoints.normalizedHaarMeasure F G V₁).IsMulLeftInvariant := by
    unfold AdelicSubgroupPoints.normalizedHaarMeasure
    infer_instance
  have hτ : MeasurePreserving τ (intertwiningMeasure F p iU j wA) (intertwiningMeasure F p iU j' wB) :=
    LeftCosetSpace.measurePreserving_discreteQuotientMeasure α Γ Γ' hstab
      (isDiscrete_intertwiningRationalSubgroup F p iU j wA)
      (isDiscrete_intertwiningRationalSubgroup F p iU j' wB) _ _ hpres
  let b := σ (rationalInnerPoint F G s)
  let f := intertwiningIntegrand hK π σ iU j k w φ lam e
  let f' := intertwiningIntegrand hK π σ iU j' k' (s * w) φ lam (b * e)
  have hcomp : f' ∘ τ = f := by
    funext x
    refine Quotient.inductionOn x (fun y => ?_)
    change f' (τ (LeftCosetSpace.mk Γ y)) = f (LeftCosetSpace.mk Γ y)
    dsimp only [f', f]
    rw [LeftCosetSpace.measurableEquivOfMulEquiv_mk,
      coverIntertwiningIntegrand_mk hK iU j' (s * w) hπ hσ hjU hk' hU hφ,
      coverIntertwiningIntegrand_mk hK iU j w hπ hσ hjU hk hU hφ, ← hLift y,
      rationalInnerPoint_mul, map_mul]
    change parameterTwist hK π φ lam ((b * σ (rationalInnerPoint F G w))⁻¹ *
      (b * k y * b⁻¹) * (b * e)) = _
    congr 1
    group
  change (∫ x, f' x ∂intertwiningMeasure F p iU j' wB) = ∫ x, f x ∂intertwiningMeasure F p iU j wA
  rw [← hτ.integral_comp τ.measurableEmbedding f', ← hcomp]
  rfl

end Integral

/-- Rational target conjugation preserves the Weyl condition and scales the
covering normalized operator by the target height of the conjugating point. -/
def CoverIntertwiningConjugateTargetStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left]
    (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left] (l' : M' ⟶ Q)
    (π' : Q ⟶ M') (w s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    let q' := q ≫ (G.innerIso s).hom
    ∀ [IsClosedImmersion q'.hom.hom.left] [IsClosedImmersion (iV ≫ q').hom.hom.left],
    IsWeylConjugation p l q l' w c → LeviSubgroup.IsGeometricUnipotentRadical iU → IsUnipotent V →
    ∀ (E : Type v) [Group E] [TopologicalSpace E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E)
      (jV : parabolicUnipotentImage F q iV →* E) (jV' : parabolicUnipotentImage F q' iV →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ _ jU → IsUnipotentLift π σ _ jV → IsUnipotentLift π σ _ jV' →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K)
      (hQ : IsIwasawaCompact q K) (φ : E → ℂ),
        (∀ n : parabolicUnipotentImage F p iU, ∀ e, φ (jU n * e) = φ e) →
    let b := σ (rationalInnerPoint F G s)
    IsWeylConjugation p l q' l' (s * w) c ∧
      ∃ hQ' : IsIwasawaCompact q' K,
        (∀ mu e, hQ'.heightPower mu (π (b * e)) =
          hQ.heightPower mu (π e) * hQ'.heightPower mu (π b)) ∧
        ∀ lam e,
          intertwiningOperator hK hQ' π σ iU l iV jV' c π' (s * w) φ lam (b * e) =
            hQ'.heightPower (-weylParameter l c π' lam) (π b) *
              intertwiningOperator hK hQ π σ iU l iV jV c π' w φ lam e

theorem coverIntertwiningConjugateTarget : CoverIntertwiningConjugateTargetStatement.{u, v} := by
  intro F _ _ G P M U Q M' V _ _ _ _ _ p _ iU l q _ iV _ l' π' w s c q' _ _
    hw hU hV E _ _ π σ jU jV jV' hπ hσ hjU hjV hjV' K hK hQ φ hφ b
  have hw' : IsWeylConjugation p l q' l' (s * w) c := ⟨hw.isIso, by
    simpa only [q', Category.assoc, innerIso_mul_inv, Iso.hom_inv_id_assoc] using hw.comp_eq⟩
  obtain ⟨hQ', hheight⟩ := eisensteinConjugateParabolicHeight F G Q q s K hQ
  have hheight' (mu) (e : E) : hQ'.heightPower mu (π (b * e)) =
      hQ.heightPower mu (π e) * hQ'.heightPower mu (π b) := by
    rw [map_mul, show π b = innerAdelicPoint F G s from hσ _]
    exact hheight mu (π e)
  let incl := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)
  let incl' := Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q' iV)
  have hk : IsUnipotentLift π σ _ (jV.comp incl) :=
    ⟨hjV.continuous.comp (continuous_subtype_val.subtype_mk _), fun x => hjV.lift (incl x),
      fun x hx => hjV.rational (incl x) hx⟩
  have hk' : IsUnipotentLift π σ _ (jV'.comp incl') :=
    ⟨hjV'.continuous.comp (continuous_subtype_val.subtype_mk _), fun x => hjV'.lift (incl' x),
      fun x hx => hjV'.rational (incl' x) hx⟩
  refine ⟨hw', hQ', hheight', fun lam e => ?_⟩
  have hI := coverIntertwiningIntegral_conjugate_target hK (iV ≫ q) (iV ≫ q') s w
    (Category.assoc _ _ _).symm hU hV hπ hσ hjU hk hk' hφ lam e
  unfold intertwiningOperator
  rw [hheight', hI]
  ring

end Langlands.Covering.CentralCover
