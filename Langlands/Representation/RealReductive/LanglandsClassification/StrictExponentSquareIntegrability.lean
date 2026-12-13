import Langlands.Representation.RealReductive.HilbertCoefficientPolynomials
import Langlands.Representation.RealReductive.LanglandsClassification.PolynomialSplitCharacter
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeGeometry
import Langlands.Representation.RealReductive.OppositeParabolicRho
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientReductionProof
import Langlands.Representation.RealReductive.ZeroReductiveProjection

/-! # Square integrability from strict ordinary exponents -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
open NilradicalVanishing CoefficientShift

universe u v w w'
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {π : HilbertRepresentation.{v, w} G}
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}

local notation "V" => harishChandraSpace R π.toFrechet

private theorem exists_family (hR : R.IsInnerType) (P : ParabolicPair R)
    (C : CoefficientExpansion P (R.maximalCompact × R.maximalCompact) → (G → ℂ) → Prop)
    (hexp : ∀ f : G → ℂ, Continuous f → IsEnvelopingCenterFiniteFunction R f → IsKBifiniteFunction R f →
      ∃ E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact),
        E.IsChamberExpansion f ∧ E.HasFiniteLeadingExponents ∧ E.GrowthCriterion f ∧ C E f)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hadm : Archimedean.IsAdmissible π.action R.maximalCompact)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ) :
    Nonempty (HilbertCoefficientFamily P π C) := by
  have hex (x y : V) : ∃ E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact),
      E.IsChamberExpansion (coefficient π x y) ∧ E.HasFiniteLeadingExponents ∧
      E.GrowthCriterion (coefficient π x y) ∧ C E (coefficient π x y) := by
    have hyZ : IsEnvelopingCenterFinite R dπ y :=
      isEnvelopingCenterFinite_of_admissible R h.2.2
        (isAdmissibleGKModule_of_isHarishChandraModuleOf hadm h)
        (fun k z hz => innerTypeEnvelopingCenter 𝔸 G R hR k z hz) y
    let ℓ : StrongDual ℂ π.Space := innerSL ℂ (vec x)
    have hZ : IsEnvelopingCenterFiniteFunction R (coefficient π x y) :=
      isEnvelopingCenterFiniteFunction_coefficient π.toFrechet dπ h.2.1 ℓ y hyZ
    have hKb := isKBifiniteFunction_coefficient_of_compactUnitary hK (vec x) (vec y) x.2.1 y.2.1
    exact hexp _ (NilradicalVanishing.continuous_coefficient x y) hZ hKb
  choose E h₁ h₂ h₃ h₄ using hex
  exact ⟨⟨E, h₁, h₂, h₃, h₄⟩⟩

/-- On the opposite chamber each matrix coefficient exponent is dominated by
an ordinary normalized exponent of the original module. -/
theorem HilbertCoefficientFamily.dominated_by_splitCoinvariantExponent
    (hR : R.IsInnerType) (L : ParabolicPair R) (hL : L.IsMinimal)
    {C : CoefficientExpansion L.opposite (R.maximalCompact × R.maximalCompact) → (G → ℂ) → Prop}
    (F : HilbertCoefficientFamily L.opposite π C)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hadm : Archimedean.IsAdmissible π.action R.maximalCompact)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (X : GKModule.{u,v,w'} R) (hX : X.IsIrreducible) (hA : X.IsAdmissible)
    (heq : X.IsEquivalent (GKModule.ofRepresentation π.toFrechet ρ dπ h))
    {x y : V} {ν : L.opposite.ComplexDual} (hν : ν ∈ (F.expansion x y).exponents) :
    ∃ μ ∈ X.splitCoinvariantExponents L,
      ∀ H ∈ L.opposite.closedPositiveChamber, (ν H).re ≤ (μ H).re := by
  have hirr : Archimedean.IsIrreducibleGKModule ρ dπ :=
    NilradicalQuotientReduction.isIrreducible_of_isEquivalent heq hX
  have hmin : L.opposite.IsMinimal := hL
  obtain ⟨μ, ⟨a, b, hab⟩, hmax, hle⟩ := F.exists_maximal_polynomial hR hmin h hadm hirr hK hν
  refine ⟨μ, ?_, hle⟩
  obtain ⟨e, he⟩ := heq
  let p := (F.polynomialMap hR hmin μ a).comp e.toLinearMap
  have hint (Y : R.complexLieAlgebra) (z : X.Space) :
      p (X.lieAction Y z) = F.polynomialMap hR hmin μ a (dπ Y (e z)) := by
    rw [show p (X.lieAction Y z) = F.polynomialMap hR hmin μ a
      (e.toLinearMap (X.lieAction Y z)) from rfl, he.2]
    rfl
  apply X.mem_splitCoinvariantExponents_of_polynomial L hR hL hX hA μ p
  · intro hp
    obtain ⟨z, rfl⟩ := e.surjective b
    exact hab (LinearMap.congr_fun hp z)
  · apply X.nilradicalPower_le_ker_of_root L p
    intro α hα Y hY z
    rw [hint]
    have hβ : -α ∈ L.opposite.positiveRoots :=
      (TemperedOpposite.mem_opposite_positiveRoots_iff L _).mpr ⟨α, hα, rfl⟩
    apply F.polynomialMap_root hR hmin h hK μ hmax a (e z) hβ
    change (Y : 𝔸) ∈ L.rootSpace (- -α)
    rw [neg_neg]
    exact hY
  · intro H z
    refine (hint ((1 : ℂ) ⊗ₜ[ℝ] (⟨H, L.splitPart_le H.2⟩ : R.lieAlgebra)) z).trans ?_
    have hr (H : L.opposite.splitPart) : L.opposite.rho H = -L.rho H := DFunLike.congr_fun L.opposite_rho H
    have hd := F.polynomialMap_split hR hmin h μ a (e z) H
    erw [hr H, Complex.ofReal_neg, sub_neg_eq_add] at hd
    exact hd

/-- The comparison needs only the sufficient condition for square integrability
on the opposite chamber, with respect to the given measure. -/
theorem memLp_coefficient_of_chamber_bound
    (hR : R.IsInnerType)
    (X : GKModule.{u,v,w'} R) (hX : X.IsIrreducible) (hA : X.IsAdmissible)
    (L : ParabolicPair R) (hL : L.IsMinimal)
    (hstrict : ∀ ν ∈ X.splitCoinvariantExponents L, ∀ H ∈ L.closedPositiveChamber,
      H ≠ 0 → 0 < (ν H).re)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hadm : Archimedean.IsAdmissible π.action R.maximalCompact)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (heq : X.IsEquivalent (GKModule.ofRepresentation π.toFrechet ρ dπ h))
    [MeasurableSpace R.zeroGroup] (m : Measure R.zeroGroup)
    (hexp : ∀ f : G → ℂ, Continuous f → IsEnvelopingCenterFiniteFunction R f → IsKBifiniteFunction R f →
      ∃ E : CoefficientExpansion L.opposite (R.maximalCompact × R.maximalCompact),
        E.IsChamberExpansion f ∧ E.HasFiniteLeadingExponents ∧ E.GrowthCriterion f ∧
          ((∀ ν ∈ E.leadingExponents, ∀ H ∈ L.opposite.closedPositiveChamber,
            (∃ α ∈ L.opposite.positiveRoots, 0 < α H) → (ν H).re < 0) →
            MemLp (fun g : R.zeroGroup => f (g : G)) 2 m)) (x y : V) :
    MemLp (fun g : R.zeroGroup => coefficient π x y (g : G)) 2 m := by
  obtain ⟨F⟩ := exists_family hR L.opposite (fun E f =>
    (∀ ν ∈ E.leadingExponents, ∀ H ∈ L.opposite.closedPositiveChamber,
      (∃ α ∈ L.opposite.positiveRoots, 0 < α H) → (ν H).re < 0) →
      MemLp (fun g : R.zeroGroup => f (g : G)) 2 m) hexp h hadm hK
  apply F.integrability x y
  intro ν hν H hH hroot
  obtain ⟨μ, hμ, hle⟩ := F.dominated_by_splitCoinvariantExponent hR L hL h hadm hK X hX hA
    heq hν.1
  have hne : H ≠ 0 := by
    obtain ⟨α, _, hα⟩ := hroot
    intro hz
    simp [hz] at hα
  let T : L.splitPart := H
  have hneg : -T ∈ L.closedPositiveChamber := by
    intro α hα
    rw [map_neg]
    exact hH (-α) ((TemperedOpposite.mem_opposite_positiveRoots_iff L _).mpr ⟨α, hα, rfl⟩)
  have hlt := hstrict μ hμ (-T) hneg (neg_ne_zero.mpr hne)
  rw [map_neg, Complex.neg_re, neg_pos] at hlt
  exact (hle H hH).trans_lt hlt

/-- Strict ordinary minimal exponents give square-integrability of all smooth
compact-finite matrix coefficients, assuming coefficient asymptotics. -/
theorem memLp_coefficient_of_strict_exponents (hAsym : CoefficientAsymptoticsStatement.{u,v})
    (hR : R.IsInnerType) (hZ : R.zeroGroup = ⊤)
    (X : GKModule.{u,v,w'} R) (hX : X.IsIrreducible) (hA : X.IsAdmissible)
    (L : ParabolicPair R) (hL : L.IsMinimal)
    (hstrict : ∀ ν ∈ X.splitCoinvariantExponents L, ∀ H ∈ L.closedPositiveChamber,
      H ≠ 0 → 0 < (ν H).re)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hadm : Archimedean.IsAdmissible π.action R.maximalCompact)
    (hK : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ)
    (heq : X.IsEquivalent (GKModule.ofRepresentation π.toFrechet ρ dπ h))
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (m : Measure R.zeroGroup)
    (hm : m.IsHaarMeasure) (x y : V) :
    MemLp (fun g : R.zeroGroup => coefficient π x y (g : G)) 2 m := by
  refine memLp_coefficient_of_chamber_bound hR X hX hA L hL hstrict h hadm hK heq m ?_ x y
  intro f _ hz hk
  obtain ⟨E, h₁, h₂, h₃, h₄, -⟩ := hAsym 𝔸 G R hR L.opposite hL f hz hk
  refine ⟨E, h₁, h₂, h₃, fun hneg => ?_⟩
  have htriv (a : R.splitComponent) : (a : G) = 1 :=
    R.eq_one_of_mem_zeroGroup_of_mem_splitComponent hR (hZ ▸ Subgroup.mem_top _) a.property
  have hchar : ∃ χ : R.splitComponent →* ℂˣ, Continuous χ ∧ (∀ a, ‖(χ a : ℂ)‖ = 1) ∧
      ∀ (a : R.splitComponent) (g : G),
        f ((a : G) * g) = (χ a : ℂ) * f g := by
    refine ⟨1, continuous_const, by simp, fun a g => ?_⟩
    simp [htriv a]
  have hsquare := (h₄ hchar 2 (by norm_num) m hm).2 (by simpa using hneg)
  simpa using hsquare

end Langlands.RealReductive
