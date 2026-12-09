import Langlands.Covering.CentralCoverIntertwiningRadicalInvariance
import Langlands.Covering.CentralCoverEisensteinRationalCosets

/-! # Rational target Levi invariance of covering intertwining integrals -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.QuotientIntegration
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)
open Langlands.Global.EisensteinConstantTerm

/-- Left translation by the rational lift of a target Levi point preserves the covering
intertwining integral and integrability of its integrand. -/
def CoverIntertwiningRationalLeviInvarianceStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine V.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
    (q : Q ⟶ G) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left] (l' : M' ⟶ Q)
    (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
    IsWeylConjugation p l q l' w c →
    LeviSubgroup.IsGeometricUnipotentRadical iU → IsRationalLeviSubgroup l →
    LeviSubgroup.IsGeometricUnipotentRadical iV →
    ∀ (E : Type v) [Group E] [TopologicalSpace E]
      (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E),
      IsFiniteCentralCovering π → IsRationalLift π σ →
    let Ua := parabolicUnipotentImage F p iU
    let Va := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q))
    ∀ (jU : Ua →* E) (jV : Va →* E), IsUnipotentLift π σ Ua jU → IsUnipotentLift π σ Va jV →
    ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact p K) (φ : E → ℂ),
      IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ →
    ∀ (lam : ComplexCharacterParameter F P) (m₀ : RationalGroupPoints F M') (e : E),
    let mA := map F M' G (l' ≫ q) (rational F M' m₀)
    let b := σ ⟨mA, rationalImage_le_rationalSubgroup (l' ≫ q) ⟨m₀, rfl⟩⟩
    let measure := intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)
    intertwiningIntegral hK π σ iU (iV ≫ q) jV w φ lam (b * e) =
        intertwiningIntegral hK π σ iU (iV ≫ q) jV w φ lam e ∧
      (Integrable (intertwiningIntegrand hK π σ iU (iV ≫ q) jV w φ lam (b * e)) measure ↔
        Integrable (intertwiningIntegrand hK π σ iU (iV ≫ q) jV w φ lam e) measure)

theorem coverIntertwiningRationalLeviInvariance :
    CoverIntertwiningRationalLeviInvarianceStatement.{u, v} := by
  intro F _ _ G P M U Q M' V _ _ _ _ p _ iU l q iV _ l' w c hw hU hl hV E _ _ π σ hπ hσ
    Ua Va jU jV hjU hjV K hK φ hφ lam m₀ e mA b measure
  let j := iV ≫ q
  let wA := innerAdelicPoint F G w
  let Γ := intertwiningRationalSubgroup F p iU j wA
  have hΓ := isDiscrete_intertwiningRationalSubgroup F p iU j wA
  let hN := hV.1.isNormal
  let mQ := rational F Q (M'.affinePointsTarget l' (CommAlgCat.of F F) m₀)
  have hmQ : mQ = map F M' Q l' (rational F M' m₀) := (map_rational_eq_rational l' m₀).symm
  have hmA : map F Q G q mQ = mA := by
    change map F Q G q mQ = map F M' G (l' ≫ q) (rational F M' m₀)
    rw [hmQ, map_comp_apply_of_hom]
  have hmP : map F P G p (rational F P (M'.affinePointsTarget (c ≫ l) (CommAlgCat.of F F) m₀)) =
      wA⁻¹ * mA * wA := by
    rw [← map_rational_eq_rational (c ≫ l) m₀, map_comp_apply_of_hom (p := l) c]
    dsimp only [mA, wA]
    rw [map_comp_apply_of_hom (p := q) l']
    exact hw.adelic_comp_eq (rational F M' m₀)
  let α := conjAdelic q iV hN mQ
  have hClosed : IsClosed (Va : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : LocallyCompactSpace Va := hClosed.locallyCompactSpace
  let : PolishSpace Va := hClosed.polishSpace
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j)) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F j hV.1.smooth
      hV.1.connectedSpace hV.1.isUnipotent
  let ΓV := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range j)
  have hΓV := AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G (SubgroupFunctor.range j)
  let : Countable ΓV := countable_rationalSubgroup _
  let ν := AdelicSubgroupPoints.normalizedHaarMeasure F G (SubgroupFunctor.range j)
  let : ν.IsMulLeftInvariant := by
    dsimp only [ν, AdelicSubgroupPoints.normalizedHaarMeasure]; infer_instance
  have hαV : ∀ v, α v ∈ ΓV ↔ v ∈ ΓV := conjAdelic_mem_rationalSubgroup_iff q iV hN _
  have hmpV : MeasurePreserving α ν ν :=
    measurePreserving_of_preserves ΓV
      (LeftCosetSpace.measurableSet_fundamentalDomain ΓV hΓV)
      (LeftCosetSpace.fundamentalDomain_unique ΓV hΓV) α hαV Measure.haar
      (haar_fundamentalDomain_ne_zero _) (haar_fundamentalDomain_ne_top _) _
  have hstab : ∀ v, α v ∈ Γ ↔ v ∈ Γ := by
    intro v
    have hH := conjAdelic_mem_intertwiningAdelicStabilizer_iff iU iV hw hU.1.isNormal hN
      (rational F M' m₀) v
    rw [← hmQ] at hH
    change α v ∈ intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w) ↔
      v ∈ intertwiningRationalSubgroup F p iU j (innerAdelicPoint F G w)
    rw [intertwiningRationalSubgroup_eq_rational_inf_stabilizer, Subgroup.mem_inf,
      Subgroup.mem_inf, hαV v, hH]
  let τ := LeftCosetSpace.measurableEquivOfMulEquiv α Γ Γ hstab
  have hτ : MeasurePreserving τ measure measure :=
    LeftCosetSpace.measurePreserving_discreteQuotientMeasure α Γ Γ hstab hΓ hΓ ν ν hmpV
  let wi := rationalInnerPoint F G w
  let mF : rationalSubgroup F G := ⟨mA, rationalImage_le_rationalSubgroup (l' ≫ q) ⟨m₀, rfl⟩⟩
  let δ := wi⁻¹ * mF * wi
  have hδP : δ.val ∈ rationalImage F p :=
    ⟨M'.affinePointsTarget (c ≫ l) (CommAlgCat.of F F) m₀, hmP⟩
  have hαact (v : Va) : (α v).val = (MulAut.conj (π b)).toMonoidHom v.val := by
    change (α v).val = π b * v.val * (π b)⁻¹
    rw [conjAdelic_coe, hmA, show π b = mA from hσ mF]
  have hαLift (v : Va) : b * jV v * b⁻¹ = jV (α v) := by
    have hc (z : (map F V G j).toMonoidHom.range) :
        (MulAut.conj (π b)).toMonoidHom z.val ∈ Va := by
      rw [← hαact z]
      exact (α z).property
    let : Smooth V.X.hom := hV.1.smooth
    have h := coverUnipotentConjugation F G V j hV.1.isUnipotent inferInstance E π hπ Va
      jV jV hjV.lift hjV.lift b hc v
    exact h.trans (congrArg jV (Subtype.ext (hαact v).symm))
  have hφU (n : Ua) (y : E) : φ (jU n * y) = φ y :=
    hφ _ (Subgroup.mem_sup_left ⟨n, rfl⟩) y
  let L := intertwiningIntegrand hK π σ iU j jV w φ lam (b * e)
  let R := intertwiningIntegrand hK π σ iU j jV w φ lam e
  have hcomp : L ∘ τ = R := by
    funext x
    refine Quotient.inductionOn x (fun v => ?_)
    change L (τ (LeftCosetSpace.mk Γ v)) = R (LeftCosetSpace.mk Γ v)
    dsimp only [L, R]
    rw [LeftCosetSpace.measurableEquivOfMulEquiv_mk,
      coverIntertwiningIntegrand_mk hK iU j w hπ hσ hjU hjV hU hφU,
      coverIntertwiningIntegrand_mk hK iU j w hπ hσ hjU hjV hU hφU, ← hαLift v]
    have hrearr : (σ wi)⁻¹ * (b * jV v * b⁻¹) * (b * e) =
        σ δ * ((σ wi)⁻¹ * jV v * e) := by
      change (σ wi)⁻¹ * (b * jV v * b⁻¹) * (b * e) =
        σ (wi⁻¹ * mF * wi) * ((σ wi)⁻¹ * jV v * e)
      simp only [map_mul, map_inv, show σ mF = b from rfl]
      group
    rw [hrearr, parameterTwist_rational_mul hK hσ hjU hφ hl hU lam δ hδP]
  constructor
  · change (∫ x, L x ∂measure) = ∫ x, R x ∂measure
    calc
      (∫ x, L x ∂measure) = ∫ x, (L ∘ τ) x ∂measure :=
        (hτ.integral_comp τ.measurableEmbedding L).symm
      _ = _ := by rw [hcomp]
  · change Integrable L measure ↔ Integrable R measure
    rw [← hcomp]
    exact (hτ.integrable_comp_emb τ.measurableEmbedding).symm

end Langlands.Covering.CentralCover
