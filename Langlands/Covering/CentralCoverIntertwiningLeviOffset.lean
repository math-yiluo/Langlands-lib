import Langlands.Covering.CentralCoverIntertwiningClosedQuotient
import Langlands.Global.AdelicIntertwiningStabilizerModulusProof

/-!
# The half-modulus factor for covering intertwining integrals
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints EisensteinConstantTerm
open Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom]
  [IsAffine V.X.left] [IsAffineHom V.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {q : Q ⟶ G} {iV : V ⟶ Q} {l' : M' ⟶ Q} [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X} {c : M' ⟶ M}
  (hW : IsWeylConjugation p l q l' w c)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {jU : parabolicUnipotentImage F p iU →* E} (hjU : IsUnipotentLift π σ _ jU)
  {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E}
  (hjV : IsUnipotentLift π σ _ jV)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

local notation "j" => (iV ≫ q)
local notation "Va" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
local notation "Γ" => intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)
local notation "μ" => intertwiningMeasure F p iU j (innerAdelicPoint F G w)
local notation "wi" => σ (rationalInnerPoint F G w)

/-- Translating the covering intertwining integral by a lifted target Levi
point introduces the ratio of half-moduli and the inducing character power.
The translated integrand is integrable exactly when the corresponding
source translate is integrable. -/
def CoverIntertwiningLeviOffsetStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := hW
  have := hπ
  have := hσ
  have := hjU
  have := hjV
  have := ‹IsTopologicalGroup E›
  have := ‹IsAffine Q.X.left›
  have := ‹LocallyOfFiniteType G.X.hom›
  have := ‹LocallyOfFiniteType P.X.hom›
  have := ‹LocallyOfFiniteType Q.X.hom›
  have := ‹IsAffine V.X.left›
  have := ‹IsAffineHom V.X.hom›
  IsConnectedReductive G →
    IsParabolicSubgroup p → LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l →
    IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV → IsRationalLeviSubgroup l' →
    ∀ (m : AdelicGroupPoints F M') (b : E), π b = map F Q G q (map F M' Q l' m) →
    ∀ φ : E → ℂ, Continuous φ → (∀ n e, φ (jU n * e) = φ e) →
    ∀ (lam : ComplexCharacterParameter F P) (e : E),
      let xP := map F M' P (c ≫ l) m
      let xQ := map F M' Q l' m
      let shifted y := φ ((wi⁻¹ * b * wi) * y)
      let scalar := parameterPower F Q (halfModulusParameter F Q) xQ *
        parameterPower F P (lam - halfModulusParameter F P) xP
      intertwiningIntegral hK π σ iU j jV w φ lam (b * e) =
        scalar * intertwiningIntegral hK π σ iU j jV w shifted lam e ∧
      (Integrable (intertwiningIntegrand hK π σ iU j jV w φ lam (b * e)) μ ↔
        Integrable (intertwiningIntegrand hK π σ iU j jV w shifted lam e) μ)

set_option maxHeartbeats 1800000 in
theorem coverIntertwiningLeviOffset : CoverIntertwiningLeviOffsetStatement hW hπ hσ hjU hjV hK := by
  intro hG hP hU hl hQ hV hl' m b hb φ hφ hφU lam e xP xQ shifted scalar
  let hi : IsClosedSubgroup (iU ≫ p) :=
    hU.1.isClosedSubgroup.comp (inferInstance : IsClosedImmersion p.hom.hom.left)
  let : Smooth V.X.hom := hV.1.smooth
  let hVc := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : LocallyCompactSpace Va := hVc.locallyCompactSpace
  let S := intertwiningAdelicStabilizer p iU j w
  let hSc : IsClosed (S : Set Va) :=
    (intertwiningStabilizer p iU j w (inferInstance : IsClosedImmersion (iV ≫ q).hom.hom.left)
      hi hV.1.isUnipotent).1
  let : LocallyCompactSpace S := hSc.locallyCompactSpace
  let α := conjAdelic q iV hV.1.isNormal xQ
  let hα := conjAdelic_mem_intertwiningAdelicStabilizer_iff iU iV hW hU.1.isNormal hV.1.isNormal m
  let Φ := parameterTwist hK π φ lam
  have hΦc : Continuous Φ :=
    hφ.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
  have hΦU (n : parabolicUnipotentImage F p iU) (y : E) : Φ (jU n * y) = Φ y := by
    simp only [Φ, parameterTwist, map_mul, hjU.lift n, hφU]
    obtain ⟨z, hz⟩ := n.property
    change map F U G (iU ≫ p) z = n.val at hz
    rw [← hz, hK.heightPower_unipotent_mul hU.1.isUnipotent]
  have hAct (n : Va) : (α n).val = π b * n.val * (π b)⁻¹ := by
    dsimp only [α, xQ]
    rw [conjAdelic_coe, hb]
  let hUs : LocallyOfFiniteType U.X.hom := by let := hU.1.smooth; infer_instance
  obtain ⟨hiEq, hiInt⟩ := coverIntertwiningIntegralConjugation F G P U V p iU j w hi hUs
    hU.1.isUnipotent hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent E π σ hπ hσ
    jU jV hjU.lift hjV Φ hΦc hΦU b α hα hAct e
  have hOffset := intertwiningStabilizerModulus F G P M U Q M' V p iU l q iV l' w c hG
    hP hU hl hQ hV hl' hW hi hV.1.isUnipotent hU.1.isNormal hV.1.isNormal m
  have hProj : π (wi⁻¹ * b * wi) = map F P G p xP := by
    simp only [map_mul, map_inv, hσ (rationalInnerPoint F G w), hb]
    change _ = map F P G p (map F M' P (c ≫ l) m)
    rw [map_comp_apply_of_hom]
    exact (hW.adelic_comp_eq m).symm
  have hMove : (fun x : LeftCosetSpace Γ => Φ (wi⁻¹ * b * jV (Quotient.out x) * e)) =
      fun x => parameterPower F P lam xP * intertwiningIntegrand hK π σ iU j jV w shifted lam e x := by
    funext x
    let y := wi⁻¹ * jV (Quotient.out x) * e
    have hsplit : wi⁻¹ * b * jV (Quotient.out x) * e = (wi⁻¹ * b * wi) * y := by
      dsimp only [y]
      group
    rw [hsplit]
    change parameterTwist hK π φ lam ((wi⁻¹ * b * wi) * y) =
      parameterPower F P lam xP * (φ ((wi⁻¹ * b * wi) * y) * hK.heightPower lam (π y))
    rw [parameterTwist, map_mul, hProj, hK.heightPower_map_mul]
    ring
  change (∫ x, Φ (wi⁻¹ * jV (Quotient.out x) * (b * e)) ∂μ) = _ ∧
    (Integrable (fun x => Φ (wi⁻¹ * jV (Quotient.out x) * (b * e))) μ ↔ _)
  rw [hiEq, hiInt, hMove, integral_const_mul]
  constructor
  · have hAdd : parameterPower F P (-halfModulusParameter F P) xP * parameterPower F P lam xP =
        parameterPower F P (lam - halfModulusParameter F P) xP := by
      rw [← neg_add_eq_sub]
      simp only [parameterPower, map_add, LinearMap.add_apply, Complex.exp_add]
    rw [show (((mulEquivHaarChar α / mulEquivHaarChar (subgroupAutomorphism S α hα) : ℝ≥0) : ℝ) : ℂ) =
        parameterPower F Q (halfModulusParameter F Q) xQ *
          parameterPower F P (-halfModulusParameter F P) xP from hOffset]
    dsimp only [scalar]
    rw [← hAdd]
    simp only [intertwiningIntegral, mul_assoc]
  · exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)) _

end Langlands.Covering.CentralCover
