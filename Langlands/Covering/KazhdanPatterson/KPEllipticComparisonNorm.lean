import Langlands.Covering.KazhdanPatterson.KPLinearEllipticNorm
import Langlands.Covering.KazhdanPatterson.KPFiniteEllipticNorm
import Langlands.Covering.KazhdanPatterson.KPEllipticStarWeight
import Langlands.Covering.KazhdanPatterson.KPEllipticIntegralTransfer
import Langlands.Covering.KazhdanPatterson.KPCoverRegularValues

/-! # Norm one for finite discrete elliptic comparisons -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands BaseChange HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection inl)
open GeneralLinear.Iwasawa (diagonalUnits)
open Classification (HasScalarCharacter)
open scoped Classical

attribute [local instance] trivialCoefficientAction

private theorem torus_measure {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] [LocallyCompactSpace X] (U : Subgroup X) (hu : IsClosed (U : Set X)) :
    let Q := U ⧸ (Subgroup.center X).subgroupOf U
    letI : MeasurableSpace Q := borel Q
    ∃ μ : Measure Q, μ.IsHaarMeasure := by
  have : LocallyCompactSpace U := hu.locallyCompactSpace
  have hz : IsClosed (Subgroup.center X : Set X) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : IsClosed ((Subgroup.center X).subgroupOf U : Set U) := hz.preimage continuous_subtype_val
  intro Q
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  exact ⟨Measure.haar, inferInstance⟩

/-- A finite normalized comparison on regular elliptic powers has coefficients
of total squared norm one when the covering representations are inequivalent
discrete series with a common unitary central character. -/
def KPEllipticComparisonNormStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    ∀ (μZ : Measure Q) [μZ.IsHaarMeasure] {W : Type} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear r F) W) (hπ : IsSquareIntegrable π), π.IsIrreducible →
    ∀ ω : Fˣ →* ℂˣ, HasScalarCharacter π GeneralLinear.scalar ω →
      (∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ G.Extension (V i))
      (hs : ∀ i, IsSquareIntegrableModCenter (ρ i) μZ),
    (∀ i, (ρ i).IsIrreducible) → (∀ i a v, ρ i (inl G a) v = (ε.val a : ℂ) • v) →
    (∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j) →
    ∀ cρ : ∀ i, UnitaryCentralCharacter (ρ i), (∀ i j, (cρ i).character = (cρ j).character) →
    ∀ m : ι → ℂ,
    (∀ x : GeneralLinear r F, IsRegularElliptic (x ^ n) →
      ∃ (a : ι → ℂ) (b : GeneralLinear r F → ℂ),
        (∀ i, HasCharacterValue (ρ i) (hs i).1 (kpTwistedStarMap hn K H c x) (a i)) ∧
        (∀ t, t ^ n = x ^ n → HasCharacterValue π hπ.isAdmissible t (b t)) ∧
        (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
          (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r * (∑ i, m i * a i) =
          ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
            ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) *
            ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
              (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn K H c x t) : ℂ)) →
    ∑ i, ‖m i‖ ^ 2 = 1

set_option maxHeartbeats 2400000 in
theorem kpEllipticComparisonNorm : KPEllipticComparisonNormStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro Q
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  intro μZ _ W _ _ π hπ hi ω hact hω ι _ V _ _ ρ hs hir hg hne cρ he m hcomp
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertParameter_skew hζ hH x y, inv_inv, inv_mul_cancel]
  have hK (t u : Fin r → Fˣ) : K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew t u
  have hG (t u : Fin r → Fˣ) : G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    dsimp only [G]
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  obtain ⟨S, hS⟩ := WeylTorus.exists_representativeSet F r
  let L : WeylTorus F r → Subgroup G.Extension := fun T => T.val.comap (projection G)
  let QT : WeylTorus F r → Type := fun T => L T ⧸ (Subgroup.center G.Extension).subgroupOf (L T)
  let : ∀ T, MeasurableSpace (QT T) := fun _ => borel _
  have : ∀ T, BorelSpace (QT T) := fun _ => ⟨rfl⟩
  let RT : WeylTorus F r → Type := fun T => T.val ⧸ (Subgroup.center (GeneralLinear r F)).subgroupOf T.val
  let : ∀ T, MeasurableSpace (RT T) := fun _ => borel _
  have : ∀ T, BorelSpace (RT T) := fun _ => ⟨rfl⟩
  have hμ' (T : S) : ∃ μ : Measure (RT T.val), μ.IsHaarMeasure :=
    torus_measure T.val.val T.val.isClosed_subgroup
  have hν' (T : S) : ∃ ν : Measure (QT T.val), ν.IsHaarMeasure :=
    torus_measure (L T.val) (T.val.isClosed_subgroup.preimage D.continuous_projection)
  choose μ hμ using hμ'
  choose ν hν using hν'
  choose! Θ hΘ using fun i => coverRegularValues G D hn hA (ρ i) (hs i).1 (hir i)
  choose! χ hχ using ordinaryRegularSemisimpleCharacterValues_charZero F r π hπ.isAdmissible hi
  obtain ⟨a, ha, _, hlin⟩ := kpLinearEllipticNorm F r hr S hS μ hμ π hπ hi χ (fun g h => hχ g h.1)
  obtain ⟨b, hb, hint, hcov⟩ := kpFiniteEllipticNorm F n hζ hn hA H hH r hr c hc ψ hψ D ε
    μZ S hS ν hν ρ hs hir hg hne cρ he Θ (fun i g h => hΘ i g h.1) m
  suffices hh : ∑ i, (‖m i‖ : ℂ) ^ 2 = 1 by exact_mod_cast hh
  rw [← hcov, ← hlin]
  apply tsum_congr
  intro T
  have := hμ T.val
  have := hν T.val
  symm
  apply kpEllipticIntegralTransfer F n hζ hn hA H hH r hr c hc ψ hψ D T.val.val T.property
    (μ T.val) (ν T.val) (a T) (b T) (hint T)
  · intro y hy
    by_contra h
    exact hy ((hb T y).trans (ite_eq_right h))
  · intro t ht
    have hx : IsRegularElliptic (t.val ^ n) := by
      obtain ⟨g, hreg, heq⟩ := T.property
      apply isRegularElliptic_of_regular_mem_centralizer hr hreg ht
      rw [heq]
      exact (t ^ n : T.val.val.val).property
    obtain ⟨v, w, hv, hw, heq⟩ := hcomp t.val hx
    obtain ⟨hgood, hweight⟩ := kpEllipticStarWeight hr hn hζ K H c hH hG ε ω hω π
      hπ.isAdmissible hact T.val.val t hx _ w hw heq
    let y : L T.val.val := ⟨kpTwistedStarMap hn K H c t.val, by
      change projection G (kpTwistedStarMap hn K H c t.val) ∈ T.val.val.val
      rw [projection_kpTwistedStarMap]
      exact (t ^ n : T.val.val.val).property⟩
    have hy : projection G y.val = t.val ^ n := projection_kpTwistedStarMap hn K H c _
    have hyr : IsRegularSemisimple (projection G y.val) := hy.symm ▸ ht
    have htr := kpRegular_of_regular_pow ht
    have hv' : (fun i => Θ i y.val) = v := funext fun i => (hΘ i y.val hyr).unique (hv i)
    have hw' : χ t.val = w t.val := (hχ t.val htr).unique (hw _ rfl)
    refine ⟨y, hy, ?_⟩
    rw [hb T y, ite_eq_left ⟨hyr, hgood⟩, ha T t htr, hw',
      show (⟨projection G y.val, y.property⟩ : T.val.val.val) = t ^ n from Subtype.ext hy]
    rw [← hv'] at hweight
    exact hweight

end Langlands.KazhdanPatterson
