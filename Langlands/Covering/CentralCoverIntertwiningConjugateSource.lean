import Langlands.Covering.CentralCoverIntertwiningRightLevi
import Langlands.Global.AdelicEisensteinConjugateParabolicHeight
import Langlands.Global.AdelicEisensteinStandardizationReduction
import Langlands.Global.AdelicIntertwiningStandardizationProof

/-! # Rational source conjugation of the covering intertwining operator -/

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
  {G P P₁ U U₁ Q M M₁ M' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine P₁.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} {p₁ : P₁ ⟶ G} [IsClosedImmersion p.hom.hom.left]
  [IsClosedImmersion p₁.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem rationalInnerPoint_inv
    (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) :
    rationalInnerPoint F G s⁻¹ = (rationalInnerPoint F G s)⁻¹ :=
  Subtype.ext (G.constantPoint_inv s _)

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  [IsAffine P₁.X.left] [IsClosedImmersion p.hom.hom.left]
  [IsClosedImmersion p₁.hom.hom.left] in
/-- Equality of the represented radical images identifies their adelic points
under conjugation. -/
theorem mem_parabolicUnipotentImage_conjugate
    (iU : U ⟶ P) (iU₁ : U₁ ⟶ P₁)
    (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (hU : SubgroupFunctor.range (iU ≫ p ≫ (G.innerIso s).hom) =
      SubgroupFunctor.range (iU₁ ≫ p₁))
    (g : AdelicGroupPoints F G) :
    innerAdelicPoint F G s * g * (innerAdelicPoint F G s)⁻¹ ∈
        parabolicUnipotentImage F p₁ iU₁ ↔ g ∈ parabolicUnipotentImage F p iU := by
  have hr := congrArg (AdelicSubgroupPoints.adelicPoints F G) hU
  change (map F U G (iU ≫ p ≫ (G.innerIso s).hom)).toMonoidHom.range =
    parabolicUnipotentImage F p₁ iU₁ at hr
  rw [← hr, ← Category.assoc]
  have hmap (a : AdelicGroupPoints F U) :
      map F U G ((iU ≫ p) ≫ (G.innerIso s).hom) a =
        innerAdelicPoint F G s * map F U G (iU ≫ p) a * (innerAdelicPoint F G s)⁻¹ := by
    rw [map_comp_apply_of_hom]
    exact affinePointsTarget_innerIso_hom F G s _
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change map F U G ((iU ≫ p) ≫ (G.innerIso s).hom) a =
      innerAdelicPoint F G s * g * (innerAdelicPoint F G s)⁻¹ at ha
    rw [hmap] at ha
    exact mul_left_cancel (mul_right_cancel ha)
  · rintro ⟨a, rfl⟩
    exact ⟨a, hmap a⟩

omit [IsAffine P.X.left] [IsAffine P₁.X.left] [IsClosedImmersion p.hom.hom.left]
  [IsClosedImmersion p₁.hom.hom.left] in
private theorem coverIntertwiningIntegral_eq_mul_of_stabilizer_eq
    (hK : IsIwasawaCompact p K) (hK₁ : IsIwasawaCompact p₁ K)
    (iU : U ⟶ P) (iU₁ : U₁ ⟶ P₁) (j : V ⟶ G) [IsClosedImmersion j.hom.hom.left]
    (jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E)
    (w w₁ : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (φ φ₁ : E → ℂ) (lam : ComplexCharacterParameter F P) (lam₁ : ComplexCharacterParameter F P₁)
    (κ : ℂ) (e : E)
    (hΓ : intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w) =
      intertwiningRationalSubgroup F p₁ iU₁ j (innerAdelicPoint F G w₁))
    (hTwist : ∀ z : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j),
      parameterTwist hK₁ π φ₁ lam₁ ((σ (rationalInnerPoint F G w₁))⁻¹ * jV z * e) =
        κ * parameterTwist hK π φ lam ((σ (rationalInnerPoint F G w))⁻¹ * jV z * e)) :
    intertwiningIntegral hK₁ π σ iU₁ j jV w₁ φ₁ lam₁ e =
      κ * intertwiningIntegral hK π σ iU j jV w φ lam e := by
  let B := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
  let : IsClosed (B : Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let integrate (Γ : Subgroup B) (hΓ : IsDiscrete (Γ : Set B)) (g : B → ℂ) : ℂ :=
    ∫ z : LeftCosetSpace Γ, g (Quotient.out z)
      ∂LeftCosetSpace.discreteQuotientMeasure Γ hΓ
        (AdelicSubgroupPoints.normalizedHaarMeasure F G (SubgroupFunctor.range j))
  have hEq {Γ Γ₁ : Subgroup B} (h : Γ = Γ₁) (hd : IsDiscrete (Γ : Set B))
      (hd₁ : IsDiscrete (Γ₁ : Set B)) {g g₁ : B → ℂ} (hg : ∀ z, g₁ z = κ * g z) :
      integrate Γ₁ hd₁ g₁ = κ * integrate Γ hd g := by
    subst Γ₁
    simp only [integrate, hg, integral_const_mul]
  exact hEq hΓ (isDiscrete_intertwiningRationalSubgroup F p iU j _)
    (isDiscrete_intertwiningRationalSubgroup F p₁ iU₁ j _) hTwist

variable [IsAffine Q.X.left] {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left]
  {iV : V ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left]

/-- Conjugate and re-present the source parabolic and Levi while keeping the target
and compact fixed. The resulting operator on the left-translated section is
the original operator times a scalar source height power. -/
def CoverIntertwiningConjugateSourceStatement : Prop :=
  have := ‹IsClosedImmersion p₁.hom.hom.left›;
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P₁.X.left›;
  have := ‹IsAffine P.X.left›;
  ∀ (iU : U ⟶ P) (iU₁ : U₁ ⟶ P₁) (l : M ⟶ P) (l₁ : M₁ ⟶ P₁)
    (l' : M' ⟶ Q) (c : M' ⟶ M) (π' : Q ⟶ M')
    (s w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (f : P₁ ⟶ P) (k : M₁ ≅ M),
    f ≫ p ≫ (G.innerIso s).hom = p₁ →
    l₁ ≫ f = k.hom ≫ l →
    SubgroupFunctor.range (iU ≫ p ≫ (G.innerIso s).hom) =
      SubgroupFunctor.range (iU₁ ≫ p₁) →
    IsWeylConjugation p l q l' w c →
    IsRationalLift π σ →
    ∀ (hK : IsIwasawaCompact p K) (hK₁ : IsIwasawaCompact p₁ K) (hQ : IsIwasawaCompact q K)
      (jV : parabolicUnipotentImage F q iV →* E) (φ : E → ℂ),
      let b := σ (rationalInnerPoint F G s)
      let c₁ := c ≫ k.inv
      let w₁ := w * s⁻¹
      IsWeylConjugation p₁ l₁ q l' w₁ c₁ ∧
      ∀ lam e,
        intertwiningOperator hK₁ hQ π σ iU₁ l₁ iV jV c₁ π' w₁
            (fun g => φ (b⁻¹ * g)) (parameterRestrict f lam) e =
          hK₁.heightPower (parameterRestrict f lam) (π b) *
            intertwiningOperator hK hQ π σ iU l iV jV c π' w φ lam e

theorem coverIntertwiningConjugateSource :
    CoverIntertwiningConjugateSourceStatement (p := p) (p₁ := p₁) (q := q)
      (U := U) (U₁ := U₁) (M := M) (M₁ := M₁) (M' := M') (iV := iV) (K := K) (π := π) (σ := σ) := by
  intro iU iU₁ l l₁ l' c π' s w f k hp hl hU hw hσ hK hK₁ hQ jV φ b c₁ w₁
  let t := innerAdelicPoint F G s
  let : IsIso c := hw.isIso
  have hc : c₁ ≫ l₁ ≫ f = c ≫ l := by simp only [c₁, Category.assoc, hl, Iso.inv_hom_id_assoc]
  have hwA : innerAdelicPoint F G w₁ = innerAdelicPoint F G w * t⁻¹ := by
    exact (G.constantPoint_mul w s⁻¹ _).trans (congrArg _ (G.constantPoint_inv s _))
  have hb : π b = t := hσ _
  let : IsIso (G.innerIso s).hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso (G.innerIso s))).hom)
  let : IsClosedImmersion (p ≫ (G.innerIso s).hom).hom.hom.left := by
    change IsClosedImmersion (p.hom.hom.left ≫ (G.innerIso s).hom.hom.hom.left)
    infer_instance
  obtain ⟨hKt, hheight⟩ := eisensteinConjugateParabolicHeight F G P p s K hK
  have hrestrict (lam : ComplexCharacterParameter F P) (g : AdelicGroupPoints F G) :
      hK₁.heightPower (parameterRestrict f lam) g = hKt.heightPower lam g :=
    hKt.heightPower_restrict_of_comp_eq hK₁ f hp lam g
  refine ⟨⟨by dsimp only [c₁]; infer_instance, ?_⟩, fun lam e => ?_⟩
  · calc
      c₁ ≫ l₁ ≫ p₁ = (c ≫ l ≫ p) ≫ (G.innerIso s).hom := by
        rw [← hp, ← Category.assoc l₁ f, ← Category.assoc c₁ (l₁ ≫ f), hc]
        simp only [Category.assoc]
      _ = l' ≫ q ≫ (G.innerIso w₁).inv := by
        rw [hw.comp_eq, ← G.innerIso_inv_hom w₁]
        simp only [w₁, mul_inv_rev, inv_inv, G.innerIso_mul_hom, G.innerIso_inv_hom, Category.assoc]
  · have hCompose : π' ≫ c₁ ≫ l₁ ≫ f = (𝟙 Q) ≫ π' ≫ c ≫ l := by
      rw [hc, Category.id_comp]
    have hparam := weylParameter_parameterRestrict_eq l c π' l₁ c₁ π' f (𝟙 Q) hCompose lam
    rw [parameterRestrict_id, LinearMap.id_apply] at hparam
    let j := iV ≫ q
    let lift := jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))
    let κ := hK₁.heightPower (parameterRestrict f lam) (π b)
    have hΓ : intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w) =
        intertwiningRationalSubgroup F p₁ iU₁ j (innerAdelicPoint F G w₁) := by
      ext z
      rw [mem_intertwiningRationalSubgroup_iff, mem_intertwiningRationalSubgroup_iff, hwA]
      rw [show (innerAdelicPoint F G w * t⁻¹)⁻¹ * z.val * (innerAdelicPoint F G w * t⁻¹) =
        t * ((innerAdelicPoint F G w)⁻¹ * z.val * innerAdelicPoint F G w) * t⁻¹ by group]
      rw [mem_parabolicUnipotentImage_conjugate iU iU₁ s hU]
    have hI := coverIntertwiningIntegral_eq_mul_of_stabilizer_eq (π := π) (σ := σ)
      hK hK₁ iU iU₁ j lift w w₁ φ (fun g => φ (b⁻¹ * g)) lam
      (parameterRestrict f lam) κ e hΓ (by
        intro z
        let y := (σ (rationalInnerPoint F G w))⁻¹ * lift z * e
        have harg : (σ (rationalInnerPoint F G w₁))⁻¹ * lift z * e = b * y := by
          dsimp only [w₁, b, y]
          rw [rationalInnerPoint_mul, rationalInnerPoint_inv, map_mul, map_inv, mul_inv_rev, inv_inv]
          group
        rw [harg, parameterTwist, inv_mul_cancel_left, map_mul, hb, hrestrict, hheight,
          parameterTwist, show κ = hKt.heightPower lam t from (hrestrict lam (π b)).trans (by rw [hb])]
        ring)
    unfold intertwiningOperator
    rw [hparam, hI]
    ring

end Langlands.Covering.CentralCover
