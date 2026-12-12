import Langlands.Covering.CentralCoverIntertwiningConjugateTarget
import Langlands.Covering.CentralCoverIntertwiningCompactAverage
import Langlands.Global.AdelicEisensteinStandardizationReduction
import Langlands.Global.AdelicIntertwiningStandardizationProof

/-! # Rational target conjugation with independent radical presentations -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint affinePointsTarget_innerIso_hom)

variable {F : Type u} [Field F] [NumberField F]
  {G P U V V₁ : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  [IsAffine V.X.left] [IsAffine V₁.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P}
  {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}

/-- The target integral is unchanged after rational conjugation of the represented
radical, with the Weyl representative and the argument translated by the rational point. -/
theorem coverIntertwiningIntegral_conjugateTargetRange (hK : IsIwasawaCompact p K)
    (j : V ⟶ G) (j₁ : V₁ ⟶ G) [IsClosedImmersion j.hom.hom.left]
    [IsClosedImmersion j₁.hom.hom.left]
    (s w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (hr : SubgroupFunctor.range (j ≫ (G.innerIso s).hom) = SubgroupFunctor.range j₁)
    {k : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E}
    {k₁ : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j₁) →* E}
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hV : IsUnipotent V)
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ _ jU) (hk : IsUnipotentLift π σ _ k)
    (hk₁ : IsUnipotentLift π σ _ k₁)
    {φ : E → ℂ} (hφ : ∀ n : parabolicUnipotentImage F p iU, ∀ e : E, φ (jU n * e) = φ e)
    (lam : ComplexCharacterParameter F P) (e : E) :
    intertwiningIntegral hK π σ iU j₁ k₁ (s * w) φ lam (σ (rationalInnerPoint F G s) * e) =
      intertwiningIntegral hK π σ iU j k w φ lam e := by
  let A := SubgroupFunctor.range j
  let A₁ := SubgroupFunctor.range j₁
  let B := AdelicSubgroupPoints.adelicPoints F G A
  let B₁ := AdelicSubgroupPoints.adelicPoints F G A₁
  let : IsClosed (B : Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : IsClosed (B₁ : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G j₁
  have hA : A = A₁.comap (G.innerIso s).hom := by
    change SubgroupFunctor.range j = (SubgroupFunctor.range j₁).comap _
    rw [← hr]
    exact SubgroupFunctor.range_eq_comap_of_iso_square (G.innerIso s) (Iso.refl V) (by simp)
  obtain ⟨α, ha, hrat, hpres⟩ :=
    AdelicSubgroupPoints.exists_adelicSubgroupIso_of_eq_comap F (G.innerIso s) A₁ A hA
  let t := innerAdelicPoint F G s
  let b := σ (rationalInnerPoint F G s)
  have hb : π b = t := hσ _
  have hconj (z : B) : (α z).val = t * z.val * t⁻¹ :=
    (ha z).trans (affinePointsTarget_innerIso_hom F G s z)
  have hc (z : B) : (MulAut.conj (π b)).toMonoidHom z.val ∈ B₁ := by
    change π b * z.val * (π b)⁻¹ ∈ B₁
    rw [hb, ← hconj]
    exact (α z).property
  have hft : LocallyOfFiniteType V.X.hom :=
    IsClosedSubgroup.locallyOfFiniteType (show IsClosedSubgroup j from
      inferInstanceAs (IsClosedImmersion j.hom.hom.left))
  have hLift (z : B) : b * k z * b⁻¹ = k₁ (α z) := by
    refine (coverUnipotentConjugation F G V j hV hft E π hπ B₁ k k₁ hk.lift hk₁.lift b hc z).trans
      (congrArg k₁ (Subtype.ext ?_))
    change π b * z.val * (π b)⁻¹ = (α z).val
    rw [hb, hconj]
  let wA := innerAdelicPoint F G w
  let wB := innerAdelicPoint F G (s * w)
  have hw : wB = t * wA := G.constantPoint_mul s w _
  let Γ := intertwiningRationalSubgroup F p iU j wA
  let Γ₁ := intertwiningRationalSubgroup F p iU j₁ wB
  have hstab (z : B) : α z ∈ Γ₁ ↔ z ∈ Γ := by
    change α z ∈ intertwiningRationalSubgroup F p iU j₁ wB ↔
      z ∈ intertwiningRationalSubgroup F p iU j wA
    rw [mem_intertwiningRationalSubgroup_iff, mem_intertwiningRationalSubgroup_iff,
      hrat z, hconj, hw]
    rw [show (t * wA)⁻¹ * (t * z.val * t⁻¹) * (t * wA) = wA⁻¹ * z.val * wA by group]
  let τ := LeftCosetSpace.measurableEquivOfMulEquiv α Γ Γ₁ hstab
  let : (AdelicSubgroupPoints.normalizedHaarMeasure F G A₁).IsMulLeftInvariant := by
    unfold AdelicSubgroupPoints.normalizedHaarMeasure
    infer_instance
  have hτ : MeasurePreserving τ (intertwiningMeasure F p iU j wA) (intertwiningMeasure F p iU j₁ wB) :=
    LeftCosetSpace.measurePreserving_discreteQuotientMeasure α Γ Γ₁ hstab
      (isDiscrete_intertwiningRationalSubgroup F p iU j wA)
      (isDiscrete_intertwiningRationalSubgroup F p iU j₁ wB) _ _ hpres
  let f := intertwiningIntegrand hK π σ iU j k w φ lam e
  let f₁ := intertwiningIntegrand hK π σ iU j₁ k₁ (s * w) φ lam (b * e)
  have hcomp : f₁ ∘ τ = f := by
    funext x
    refine Quotient.inductionOn x (fun y => ?_)
    change f₁ (τ (LeftCosetSpace.mk Γ y)) = f (LeftCosetSpace.mk Γ y)
    dsimp only [f₁, f]
    rw [LeftCosetSpace.measurableEquivOfMulEquiv_mk,
      coverIntertwiningIntegrand_mk hK iU j₁ (s * w) hπ hσ hjU hk₁ hU hφ,
      coverIntertwiningIntegrand_mk hK iU j w hπ hσ hjU hk hU hφ, ← hLift y,
      rationalInnerPoint_mul, map_mul]
    change parameterTwist hK π φ lam ((b * σ (rationalInnerPoint F G w))⁻¹ *
      (b * k y * b⁻¹) * (b * e)) = _
    congr 1
    group
  change (∫ x, f₁ x ∂intertwiningMeasure F p iU j₁ wB) = ∫ x, f x ∂intertwiningMeasure F p iU j wA
  rw [← hτ.integral_comp τ.measurableEmbedding f₁, ← hcomp]
  rfl

variable {M Q Q₁ M' M'₁ : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine Q.X.left] [IsAffine Q₁.X.left]
  {q : Q ⟶ G} {q₁ : Q₁ ⟶ G} [IsClosedImmersion q.hom.hom.left]
  [IsClosedImmersion q₁.hom.hom.left] {iV : V ⟶ Q} {iV₁ : V₁ ⟶ Q₁}
  [IsClosedImmersion (iV ≫ q).hom.hom.left] [IsClosedImmersion (iV₁ ≫ q₁).hom.hom.left]

/-- The normalized operator with a conjugate target and independently presented radical
differs by the target height factor at the rational conjugating point. -/
def CoverIntertwiningConjugateTargetPresentationStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  ∀ (l : M ⟶ P) (l' : M' ⟶ Q) (l'₁ : M'₁ ⟶ Q₁) (c : M' ⟶ M)
    (π' : Q ⟶ M') (π₁ : Q₁ ⟶ M'₁)
    (s w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (f : Q₁ ⟶ Q) (k : M'₁ ≅ M'),
    f ≫ q ≫ (G.innerIso s).hom = q₁ →
    l'₁ ≫ f = k.hom ≫ l' → π₁ ≫ k.hom = f ≫ π' →
    SubgroupFunctor.range (iV ≫ q ≫ (G.innerIso s).hom) =
      SubgroupFunctor.range (iV₁ ≫ q₁) →
    IsWeylConjugation p l q l' w c → LeviSubgroup.IsGeometricUnipotentRadical iU →
    IsUnipotent V → IsFiniteCentralCovering π → IsRationalLift π σ →
    IsUnipotentLift π σ _ jU →
    ∀ (jV : parabolicUnipotentImage F q iV →* E) (jV₁ : parabolicUnipotentImage F q₁ iV₁ →* E),
      IsUnipotentLift π σ _ jV → IsUnipotentLift π σ _ jV₁ →
      ∀ (hK : IsIwasawaCompact p K) (hQ : IsIwasawaCompact q K) (hQ₁ : IsIwasawaCompact q₁ K)
        (φ : E → ℂ),
        (∀ n e, φ (jU n * e) = φ e) →
        let b := σ (rationalInnerPoint F G s)
        let c₁ := k.hom ≫ c
        IsWeylConjugation p l q₁ l'₁ (s * w) c₁ ∧
        ∀ lam e,
          intertwiningOperator hK hQ₁ π σ iU l iV₁ jV₁ c₁ π₁ (s * w) φ lam (b * e) =
            hQ₁.heightPower (-weylParameter l c₁ π₁ lam) (π b) *
              intertwiningOperator hK hQ π σ iU l iV jV c π' w φ lam e

theorem coverIntertwiningConjugateTargetPresentation :
    CoverIntertwiningConjugateTargetPresentationStatement (p := p) (q := q) (q₁ := q₁)
      (iV := iV) (iV₁ := iV₁)
      (M := M) (M' := M') (M'₁ := M'₁) (K := K) (jU := jU) (π := π) (σ := σ) := by
  intro l l' l'₁ c π' π₁ s w f k hq hl hproj hr hw hU hV hπ hσ hjU
    jV jV₁ hjV hjV₁ hK hQ hQ₁ φ hφ b c₁
  let : IsIso c := hw.isIso
  have hw₁ : IsWeylConjugation p l q₁ l'₁ (s * w) c₁ := by
    refine ⟨inferInstanceAs (IsIso (k.hom ≫ c)), ?_⟩
    rw [innerIso_mul_inv, ← hq]
    calc
      c₁ ≫ l ≫ p = k.hom ≫ l' ≫ q ≫ (G.innerIso w).inv := by
        simp only [c₁, Category.assoc, hw.comp_eq]
      _ = _ := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc l'₁ f, hl, Category.assoc]
  let qs := q ≫ (G.innerIso s).hom
  let : IsIso (G.innerIso s).hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso (G.innerIso s))).hom)
  let : IsClosedImmersion qs.hom.hom.left := by
    change IsClosedImmersion (q.hom.hom.left ≫ (G.innerIso s).hom.hom.hom.left)
    infer_instance
  obtain ⟨hQs, hheight⟩ := eisensteinConjugateParabolicHeight F G Q q s K hQ
  have hHeight (mu : ComplexCharacterParameter F Q) (e : E) :
      hQ₁.heightPower (parameterRestrict f mu) (π (b * e)) =
        hQ.heightPower mu (π e) * hQ₁.heightPower (parameterRestrict f mu) (π b) := by
    rw [hQs.heightPower_restrict_of_comp_eq hQ₁ f hq mu (π (b * e)),
      hQs.heightPower_restrict_of_comp_eq hQ₁ f hq mu (π b),
      map_mul, show π b = innerAdelicPoint F G s from hσ _]
    exact hheight mu (π e)
  have hμ (lam : ComplexCharacterParameter F P) :
      weylParameter l c₁ π₁ lam = parameterRestrict f (weylParameter l c π' lam) := by
    have hc : π₁ ≫ c₁ ≫ l ≫ 𝟙 P = f ≫ π' ≫ c ≫ l := by
      simp only [c₁, Category.comp_id, ← Category.assoc, hproj]
    simpa only [parameterRestrict_id, LinearMap.id_apply] using
      weylParameter_parameterRestrict_eq l c π' l c₁ π₁ (𝟙 P) f hc lam
  refine ⟨hw₁, fun lam e => ?_⟩
  have hI := coverIntertwiningIntegral_conjugateTargetRange hK (iV ≫ q) (iV₁ ≫ q₁) s w
    (by simpa only [Category.assoc] using hr) hU hV hπ hσ hjU
    (hjV.comp_inclusion_adelicPointsRange q iV) (hjV₁.comp_inclusion_adelicPointsRange q₁ iV₁)
    hφ lam e
  unfold intertwiningOperator
  rw [hμ, ← map_neg (parameterRestrict f), hHeight, hI]
  ring

end Langlands.Covering.CentralCover
