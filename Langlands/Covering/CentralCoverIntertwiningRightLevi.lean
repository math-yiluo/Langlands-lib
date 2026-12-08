import Langlands.Covering.CentralCoverEisensteinRationalCosets
import Langlands.Global.AdelicIntertwiningRightLeviRepresentative

/-! # Right change of the rational Weyl representative on the covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint innerAdelicPoint_eq_rational)

section Integral

variable {F : Type u} [Field F] [NumberField F]
  {G P M U V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}
  {K : Subgroup (AdelicGroupPoints F G)}

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The rational subgroup point of a product is the product of the rational subgroup points. -/
theorem rationalInnerPoint_mul
    (x y : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) :
    rationalInnerPoint F G (x * y) = rationalInnerPoint F G x * rationalInnerPoint F G y :=
  Subtype.ext (G.constantPoint_mul x y _)

/-- Right multiplication of the representative by a rational source parabolic point
preserves the covering intertwining integral. -/
theorem coverIntertwiningIntegral_mul_rationalParabolic
    (hK : IsIwasawaCompact p K) (j : V ⟶ G) [IsClosedImmersion j.hom.hom.left]
    (jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j) →* E)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ P.X)
    (hσ : IsRationalLift π σ) (hjU : IsUnipotentLift π σ _ jU)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    {φ : E → ℂ} (hφ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (lam : ComplexCharacterParameter F P) (e : E) :
    intertwiningIntegral hK π σ iU j jV (w * (z ≫ p.hom.hom)) φ lam e =
      intertwiningIntegral hK π σ iU j jV w φ lam e := by
  let zF : RationalGroupPoints F P :=
    P.constantPoint z ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)))
  let zA := rational F P zF
  let t := map F P G p zA
  let wA := innerAdelicPoint F G w
  let zG := z ≫ p.hom.hom
  let w' := w * zG
  have ht : innerAdelicPoint F G zG = t := by
    dsimp only [zG, t, zA]
    rw [innerAdelicPoint_eq_rational, ← constantPoint_comp p z]
    exact DFunLike.congr_fun (rational_naturality F P p) zF
  have hw' : innerAdelicPoint F G w' = wA * t := by
    change G.constantPoint (w * zG) _ = _
    rw [constantPoint_mul]
    exact congrArg (wA * ·) ht
  have ht_normal (x : AdelicGroupPoints F G) :
      t⁻¹ * x * t ∈ parabolicUnipotentImage F p iU ↔ x ∈ parabolicUnipotentImage F p iU := by
    constructor
    · intro hx
      have h := conj_mem_adelicPoints_range p iU hU.1.isNormal zA hx
      change t * (t⁻¹ * x * t) * t⁻¹ ∈ parabolicUnipotentImage F p iU at h
      simpa only [show t * (t⁻¹ * x * t) * t⁻¹ = x by group] using h
    · intro hx
      change t⁻¹ * x * t ∈ AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p))
      simpa only [map_inv, inv_inv, t] using
        conj_mem_adelicPoints_range p iU hU.1.isNormal zA⁻¹ hx
  have hsub : intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w') =
      intertwiningRationalSubgroup F p iU j wA := by
    ext v
    rw [hw', mem_intertwiningRationalSubgroup_iff, mem_intertwiningRationalSubgroup_iff]
    apply and_congr_right
    intro _
    rw [show (wA * t)⁻¹ * v.val * (wA * t) = t⁻¹ * (wA⁻¹ * v.val * wA) * t by group]
    exact ht_normal _
  let H := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
  let : IsClosed (H : Set (AdelicGroupPoints F G)) := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let d (Γ : Subgroup H) (hΓ : IsDiscrete (Γ : Set H)) (f : H → ℂ) :=
    ∫ x, f (Quotient.out x) ∂LeftCosetSpace.discreteQuotientMeasure Γ hΓ
      (AdelicSubgroupPoints.normalizedHaarMeasure F G (SubgroupFunctor.range j))
  let f (s : rationalSubgroup F G) (v : H) :=
    parameterTwist hK π φ lam ((σ s)⁻¹ * jV v * e)
  let zR := rationalInnerPoint F G zG
  have hzR : zR.val ∈ rationalImage F p := ⟨zF, ht.symm⟩
  have hf : f (rationalInnerPoint F G w') = f (rationalInnerPoint F G w) := by
    funext v
    change parameterTwist hK π φ lam ((σ (rationalInnerPoint F G (w * zG)))⁻¹ * jV v * e) =
      parameterTwist hK π φ lam ((σ (rationalInnerPoint F G w))⁻¹ * jV v * e)
    rw [rationalInnerPoint_mul, map_mul, mul_inv_rev]
    simpa only [map_inv, mul_assoc, zR] using parameterTwist_rational_mul hK hσ hjU hφ hl hU lam
      zR⁻¹ (Subgroup.inv_mem _ hzR) ((σ (rationalInnerPoint F G w))⁻¹ * jV v * e)
  have hΓ (Γ₁ Γ₂ : Subgroup H) (h₁ : IsDiscrete (Γ₁ : Set H)) (h₂ : IsDiscrete (Γ₂ : Set H))
      (heq : Γ₁ = Γ₂) : d Γ₁ h₁ (f (rationalInnerPoint F G w)) = d Γ₂ h₂ (f (rationalInnerPoint F G w)) := by
    subst Γ₂
    rfl
  change d _ _ (f (rationalInnerPoint F G w')) = d _ _ (f (rationalInnerPoint F G w))
  rw [hf]
  exact hΓ _ _ _ _ hsub

end Integral

/-- A rational source Levi point on the right changes the Weyl representative
without changing the Weyl parameter or the covering normalized operator. -/
def CoverIntertwiningRightLeviRepresentativeStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (q : Q ⟶ G) [IsClosedImmersion q.hom.hom.left]
    (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left] (l' : M' ⟶ Q)
    (π' : Q ⟶ M') (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ M.X),
    IsWeylConjugation p l q l' w c → IsRationalLeviSubgroup l → LeviSubgroup.IsGeometricUnipotentRadical iU →
    ∀ (E : Type v) [Group E] [TopologicalSpace E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
      (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E),
      IsRationalLift π σ → IsUnipotentLift π σ _ jU →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) (hQ : IsIwasawaCompact q K)
      (φ : E → ℂ), IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
    let w' := w * (z ≫ (l ≫ p).hom.hom)
    let c' := c ≫ (M.innerIso z).inv
    IsWeylConjugation p l q l' w' c' ∧
      weylParameter (F := F) l c' π' = weylParameter l c π' ∧
      ∀ lam e,
        intertwiningOperator hK hQ π σ iU l iV jV c' π' w' φ lam e =
          intertwiningOperator hK hQ π σ iU l iV jV c π' w φ lam e

theorem coverIntertwiningRightLeviRepresentative : CoverIntertwiningRightLeviRepresentativeStatement.{u, v} := by
  intro F _ _ G P M U Q M' V _ _ _ _ _ p _ iU l q _ iV _ l' π' w c z hw hl hU E _ _ π σ jU jV
    hσ hjU K hK hQ φ hφ w' c'
  have heq : weylParameter (F := F) l c' π' = weylParameter l c π' :=
    weylParameter_comp_innerIso_inv (F := F) (l := l) c π' z
  refine ⟨hw.mul_right_levi z, heq, fun lam e => ?_⟩
  unfold intertwiningOperator
  rw [heq]
  congr 1
  simpa only [w', Grp.comp_hom_hom, Category.assoc] using
    coverIntertwiningIntegral_mul_rationalParabolic hK (iV ≫ q)
      (jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV)))
      w (z ≫ l.hom.hom) hσ hjU hl hU hφ lam e

end Langlands.Covering.CentralCover
