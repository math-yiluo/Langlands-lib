import Langlands.Covering.CentralCoverIntertwiningStandardDifference
import Langlands.Covering.CentralCoverIntertwiningConjugateTarget

/-! # Rational transport of covering difference polynomials -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint affinePointsTarget_innerIso_hom)

/-- Left translation and multiplication by a scalar transport the annihilator
to the conjugate translation point. -/
theorem IsCoverTranslationPolynomialSolution.of_left_mul {E : Type v} [Group E]
    {φ φ' : E → ℂ} {s b : E} {D : ℂ[X]} (κ : ℂ) (hφ : ∀ e, φ e = κ * φ' (s * e))
    (h : IsCoverTranslationPolynomialSolution b D φ') :
    IsCoverTranslationPolynomialSolution (s⁻¹ * b * s) D φ := by
  intro e
  have hpow (k : ℕ) : s * ((s⁻¹ * b * s) ^ k * e) = b ^ k * (s * e) := by
    rw [show (s⁻¹ * b * s) ^ k = s⁻¹ * b ^ k * s by
      simpa only [inv_inv] using conj_pow (a := s⁻¹) (b := b) (i := k)]
    group
  calc
    ∑ k ∈ Finset.range (D.natDegree + 1), D.coeff k * φ ((s⁻¹ * b * s) ^ k * e) =
        κ * ∑ k ∈ Finset.range (D.natDegree + 1), D.coeff k * φ' (b ^ k * (s * e)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hφ, hpow]
      ring
    _ = 0 := by rw [h (s * e), mul_zero]

/-- The covering difference-polynomial conclusion descends from a rational conjugate
of the target parabolic and Weyl representative. -/
def CoverDifferenceTargetConjugationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q)
    [IsClosedImmersion (iV ≫ q).hom.hom.left] (l' : M' ⟶ Q)
    (π' : Q ⟶ M') (w s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    let q' := q ≫ (G.innerIso s).hom
    ∀ [IsClosedImmersion q'.hom.hom.left] [IsClosedImmersion (iV ≫ q').hom.hom.left],
    IsWeylConjugation p l q l' w c → IsRationalLeviSubgroup l →
    LeviSubgroup.IsGeometricUnipotentRadical iU → IsUnipotent V →
    ∀ (E : Type v) [Group E] [TopologicalSpace E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E)
      (jV : parabolicUnipotentImage F q iV →* E) (jV' : parabolicUnipotentImage F q' iV →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
      IsUnipotentLift π σ _ jU → IsUnipotentLift π σ _ jV → IsUnipotentLift π σ _ jV' →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) (hQ : IsIwasawaCompact q K)
      (hQ' : IsIwasawaCompact q' K) (φ : E → ℂ), IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
    CoverDifferenceConclusion r hA hT iU iV π' (s * w) c hK hQ' π σ jV' φ →
    CoverDifferenceConclusion r hA hT iU iV π' w c hK hQ π σ jV φ

theorem coverDifference_of_conjugate_target : CoverDifferenceTargetConjugationStatement.{u, v} := by
  intro F _ _ G P M U Q M' V A _ _ _ _ _ p _ iU l a r _ _ _ hA hT q _ iV _ l' π' w s c q' _ _
    hw hl hU hV E _ _ π σ jU jV jV' hπ hσ hjU hjV hjV' K hK hQ hQ' φ hφ h
  have hφU (n : parabolicUnipotentImage F p iU) (e : E) : φ (jU n * e) = φ e :=
    hφ _ (Subgroup.mem_sup_left ⟨n, rfl⟩) e
  obtain ⟨-, _, hheight, hop⟩ := coverIntertwiningConjugateTarget F G P M U Q M' V p iU l q iV l'
    π' w s c hw hU hV E π σ jU jV jV' hπ hσ hjU hjV hjV' K hK hQ φ hφU
  let t := σ (rationalInnerPoint F G s)
  let lift := jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))
  let lift' := jV'.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q' iV))
  have hLift : IsUnipotentLift π σ _ lift := by
    refine ⟨hjV.continuous.comp (continuous_subtype_val.subtype_mk _), ?_, ?_⟩
    · exact fun x => hjV.lift _
    · exact fun x hx => hjV.rational _ hx
  have hLift' : IsUnipotentLift π σ _ lift' := by
    refine ⟨hjV'.continuous.comp (continuous_subtype_val.subtype_mk _), ?_, ?_⟩
    · exact fun x => hjV'.lift _
    · exact fun x hx => hjV'.rational _ hx
  have hCT (lam : ComplexCharacterParameter F P) (e : E) :
      coverSubgroupConstantTerm (iV ≫ q') lift' (eisensteinSeries hK π σ φ lam) (t * e) =
        coverSubgroupConstantTerm (iV ≫ q) lift (eisensteinSeries hK π σ φ lam) e :=
    coverSubgroupConstantTerm_conjugate s (iV ≫ q) (iV ≫ q') (Category.assoc _ _ _).symm
      hV hπ hσ hLift hLift' (eisensteinSeries_leftRationalInvariant hK hσ hjU hφ hl hU lam) e
  obtain ⟨b, f, k, root, ⟨x, hx⟩, hdiff, hsep, R, hR⟩ := h
  have hb : π (t⁻¹ * b * t) = map F Q G q x := by
    have hmap : map F Q G q' x =
        innerAdelicPoint F G s * map F Q G q x * (innerAdelicPoint F G s)⁻¹ := by
      rw [show q' = q ≫ (G.innerIso s).hom from rfl, map_comp_apply_of_hom]
      exact affinePointsTarget_innerIso_hom F G s (map F Q G q x)
    rw [map_mul, map_mul, map_inv, show π t = innerAdelicPoint F G s from hσ _, hx, hmap]
    group
  refine ⟨t⁻¹ * b * t, f, k, root, ⟨x, hb⟩, hdiff, hsep, R, fun lam hlam => ⟨?_, ?_⟩⟩
  · let κ := hQ'.heightPower (-weylParameter l c π' lam) (π t)
    have hκ : κ ≠ 0 := Complex.exp_ne_zero _
    refine IsCoverTranslationPolynomialSolution.of_left_mul κ⁻¹ (fun e => ?_) (hR lam hlam).1
    rw [hop, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  · let κ := hQ'.heightPower (-weylParameter l c π' lam) (π t)
    have hκ : κ ≠ 0 := Complex.exp_ne_zero _
    refine IsCoverTranslationPolynomialSolution.of_left_mul κ⁻¹ (fun e => ?_) (hR lam hlam).2
    change _ = κ⁻¹ * (hQ'.heightPower (-weylParameter l c π' lam) (π (t * e)) *
      coverSubgroupConstantTerm (iV ≫ q') lift' (eisensteinSeries hK π σ φ lam) (t * e) -
        intertwiningOperator hK hQ' π σ iU l iV jV' c π' (s * w) φ lam (t * e))
    rw [hop, hheight, hCT]
    change _ = κ⁻¹ * (_ * κ * _ - κ * _)
    field_simp
    ring

section Representative

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left] {l' : M' ⟶ Q}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} {jV : parabolicUnipotentImage F q iV →* E}

/-- A right rational Levi change preserves the covering difference-polynomial conclusion. -/
theorem CoverDifferenceConclusion.of_rightLevi
    (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (π' : Q ⟶ M') (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ M.X) (hw : IsWeylConjugation p l q l' w c)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hσ : IsRationalLift π σ) (hjU : IsUnipotentLift π σ _ jU)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hQ : IsIwasawaCompact q K)
    {φ : E → ℂ} (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (h : CoverDifferenceConclusion r hA hT iU iV π' (w * (z ≫ (l ≫ p).hom.hom))
      (c ≫ (M.innerIso z).inv) hK hQ π σ jV φ) :
    CoverDifferenceConclusion r hA hT iU iV π' w c hK hQ π σ jV φ := by
  obtain ⟨-, hparam, hop⟩ := coverIntertwiningRightLeviRepresentative F G P M U Q M' V p iU l
    q iV l' π' w c z hw hl hU E π σ jU jV hσ hjU K hK hQ φ hφ
  obtain ⟨b, f, k, root, hb, hdiff, hsep, R, hR⟩ := h
  refine ⟨b, f, k, root, hb, hdiff, hsep, R, fun lam hlam => ?_⟩
  obtain ⟨h₁, h₂⟩ := hR lam hlam
  have hopf := funext (hop lam)
  rw [hopf] at h₁ h₂
  rw [hparam] at h₂
  exact ⟨h₁, h₂⟩

end Representative

end Langlands.Covering.CentralCover
