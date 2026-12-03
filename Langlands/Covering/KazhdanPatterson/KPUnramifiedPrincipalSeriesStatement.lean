import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeyl
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex
import Langlands.Covering.KazhdanPatterson.TorusMaximalIsotropic
import Langlands.Group.GL.IntegralSubgroup
import Langlands.KTheory.HilbertNormResiduePairing

/-! # The unramified line in a genuine principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The normalized integral splitting of §0.1, with its diagonal, permutation and
    upper-unipotent restrictions. Its lifted compact open subgroup is `D.lift.range`. -/
def IsKPNormalizedIntegralSplitData : Prop :=
  D.base.toSubgroup = GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F) ∧
  (∀ (k : D.base), (∃ t : Fin r → Fˣ, k.val = diagonalUnits t) →
    D.lift k = sectionMap σ k.val) ∧
  (∀ (k : D.base), (∃ w : Equiv.Perm (Fin r), k.val = GeneralLinear.permutation r F w) →
    D.lift k = sectionMap σ k.val) ∧
  (∀ (k : D.base), k.val ∈ GeneralLinear.upperUnipotent r F →
    D.lift k ∈ (@ClosedSemidirect.Triple.U σ.Extension _ D.topology
      (kpParabolicTriple σ D hn (BlockShape.singletons r))))

/-- The lift of the full integral subgroup is compact and open. -/
theorem IsKPNormalizedIntegralSplitData.compact_open
    (hD : IsKPNormalizedIntegralSplitData σ D hn) :
    letI := D.topology
    IsCompact (D.lift.range : Set σ.Extension) ∧ IsOpen (D.lift.range : Set σ.Extension) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : T2Space F := LocalFieldTopology.t2Space F
  have hK : IsCompact (D.base : Set (GeneralLinear r F)) := by
    change IsCompact (D.base.toSubgroup : Set (GeneralLinear r F))
    rw [hD.1]
    exact GeneralLinearGroup.isCompact_integralSubgroup _ _
      (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
  let : CompactSpace D.base := isCompact_iff_compactSpace.mp hK
  have h := D.isOpenEmbedding_lift
  exact ⟨isCompact_range h.continuous, h.isOpen_range⟩

/-- The actual diagonal coordinates of the projected element of the covered torus. -/
def kpTorusCoordinates : leviPreimage (BlockShape.singletons r) σ →* (Fin r → Fˣ) :=
  let B := BlockShape.singletons r
  MonoidHom.pi (fun i => GeneralLinear.determinant.comp
    ((Pi.evalMonoidHom _ i).comp (coveredLeviBlockProjection B σ)))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem diagonalUnits_kpTorusCoordinates (x : leviPreimage (BlockShape.singletons r) σ) :
    diagonalUnits (kpTorusCoordinates σ x) = projection σ x.val := by
  let B := BlockShape.singletons r
  let m := coveredLeviBlockProjection B σ x
  change diagonalUnits (BlockShape.singletonLeviUnits F m) = _
  rw [← leviEmbedding_coveredLeviBlockProjection B σ x]
  change diagonalUnits (BlockShape.singletonLeviUnits F m) = B.leviEmbedding F m
  apply Units.ext
  rw [← GeneralLinear.BlockShape.singletonLevi_singletonLeviUnits F m,
    GeneralLinear.BlockShape.leviEmbedding_singletonLevi_val, GeneralLinear.Iwasawa.diagonalUnits_val]
  simp

/-- The prescribed tame inducing subgroup from §I.1. The diagonal projection has
    coordinates `δ tᵢ`, with `tᵢ` in `Γ₁` and `δ` in `Γ₂` of Proposition 0.3.1. -/
def kpTameInducingSubgroup (c : ℤ) : Subgroup (leviPreimage (BlockShape.singletons r) σ) :=
  let units := FML.unitGroup F
  let Γ₁ := units ⊔ (powMonoidHom n : Fˣ →* Fˣ).range
  let e := n / n.gcd ((r : ℤ) - 1 + 2 * r * c).natAbs
  let Γ₂ := units ⊔ (powMonoidHom e : Fˣ →* Fˣ).range
  (scalarPiSubgroup Γ₁ Γ₂).comap (kpTorusCoordinates σ)

/-- The restriction of the power pullback to integral diagonal matrices is trivial. -/
def IsKPUnramifiedCentralCharacter
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ) : Prop :=
  ∀ t : Fin r → Fˣ, (∀ i, t i ∈ FML.unitGroup F) →
    ω (kpTorusPowerSection σ H c n hA hσ t) = 1

/-- On the intersection of the ambient centre with the integral lift, the
    central character restricts to the trivial character. -/
def IsKPNormalizedCentralCharacter
    (ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ) : Prop :=
  ∀ z : Subgroup.center (leviPreimage (BlockShape.singletons r) σ),
    z.val.val ∈ Subgroup.center σ.Extension → z.val.val ∈ D.lift.range → ω z = 1

/-- The canonical extension condition on the tame inducing character of §I.1. -/
def KPPrincipalSeriesCharacter.IsCanonicalTame {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (P : KPPrincipalSeriesCharacter σ D ε) (c : ℤ) : Prop :=
  P.subgroup = kpTameInducingSubgroup σ c ∧
    ∀ x : P.subgroup, x.val.val ∈ D.lift.range → P.character x = 1

/-- The canonical tame extension, fixed-line dimension and normalized vector of §I.1. -/
def KPUnramifiedPrincipalSeriesAtCover
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    IsKPNormalizedIntegralSplitData σ D hn →
    letI := D.topology
    ∀ ω : Subgroup.center (leviPreimage (BlockShape.singletons r) σ) →* ℂˣ,
      Continuous ω →
      (∀ a, ω ⟨leviCoefficientInclusion σ (BlockShape.singletons r) a,
        leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a⟩ = ε.val a) →
      IsKPUnramifiedCentralCharacter σ H c hA hσ ω → IsKPNormalizedCentralCharacter σ D ω →
      (∃! P : KPPrincipalSeriesCharacter σ D ε, P.centralCharacter = ω ∧ P.IsCanonicalTame σ D c) ∧
      ∀ P : KPPrincipalSeriesCharacter σ D ε, P.centralCharacter = ω →
        let V := (P.principalSeries hn).obj
        let V₀ := fixedVectors V.representation D.lift.range
        Module.rank ℂ V₀ = 1 ∧
        (P.IsCanonicalTame σ D c → ∃! v : V₀, P.scalarValue hn v.val 1 = 1)

/-- Kazhdan–Patterson, the canonical-extension paragraph and Lemma I.1.3, for
    the parameter `c` cover with the normalized integral splitting. -/
def KPUnramifiedPrincipalSeriesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) → 0 < r →
    LocalField.residueNormalizedAbsoluteValue F (n : F) = 1 →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ hσ, KPUnramifiedPrincipalSeriesAtCover σ hn H c hA hσ

end Langlands.KazhdanPatterson
