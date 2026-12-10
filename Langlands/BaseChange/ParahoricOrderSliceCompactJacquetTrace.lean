import Langlands.BaseChange.CompactJacquetTraceFormula
import Langlands.BaseChange.ParahoricOrderSliceObtuseConstantTerm

/-! # Compact Jacquet traces of parahoric order slices -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory
  ParabolicConstantTerm RotationCosetTables TwistedVanDijk Unramified ValuativeRel
open Classical

universe u uV

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V) (hρ : IsAdmissible ρ)
  (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ)
  (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ ρ A)

local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "K" => standardMaximalCompact F.Carrier (n + 1)
local notation "T" => LocalFieldData.ofInstances F.Carrier
local notation "ρJ" => fun B : BlockShape (n + 1) => LocalFieldData.normalizedJacquet T B ρ
local notation "AJ" => fun B : BlockShape (n + 1) => kappaNormalizedJacquetEnd B hA
local notation "D" => fun (B : BlockShape (n + 1)) (h : IsAdmissible (ρJ B)) =>
  twistedDistribution (orbitalDescentLeviHaar F.Carrier B) (ρJ B) h (AJ B)
local notation "cut" => fun B : BlockShape (n + 1) =>
  SchwartzBruhat.cutoff (isClopen_compactJacquetObtuseSet (F := F.Carrier) B)

private theorem parabolicConstantTerm_eq_of_trivial_on_compact
    (hκK : ∀ k ∈ K, κ (determinant k) = 1)
    (B : BlockShape (n + 1)) (f : SchwartzBruhat G) :
    kappaParabolicConstantTerm F.Carrier B κ hκ f =
      normalizedParabolicConstantTerm F.Carrier B f := by
  apply schwartzBruhat_ext
  intro m
  rw [kappaParabolicConstantTerm_apply, normalizedParabolicConstantTerm_apply]
  congr 1
  apply integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  rw [hκK k.val k.property, Circle.coe_one, one_mul]

private theorem obtuseTwistedDistribution_compactConjugation
    (hκK : ∀ k ∈ K, κ (determinant k) = 1)
    (B : BlockShape (n + 1)) (hJ : IsAdmissible (ρJ B))
    (l : B.Levi F.Carrier) (hl : B.leviEmbedding F.Carrier l ∈ K)
    (ψ : SchwartzBruhat (B.Levi F.Carrier)) :
    D B hJ (cut B (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph l) ψ)) =
      D B hJ (cut B ψ) := by
  let e := Distribution.conjugationHomeomorph l
  have hcut : cut B (Hecke.TestFunction.pullback e ψ) = Hecke.TestFunction.pullback e (cut B ψ) := by
    apply schwartzBruhat_ext
    intro m
    change (compactJacquetObtuseSet B).indicator (fun x => ψ (e x)) m =
      (compactJacquetObtuseSet B).indicator ψ (e m)
    have hdet : (fun i => determinant ((e m) i)) = fun i => determinant (m i) := by
      funext i
      change determinant (l i * m i * (l i)⁻¹) = determinant (m i)
      rw [map_mul, map_mul, map_inv, mul_comm (determinant (l i)) (determinant (m i)),
        mul_inv_cancel_right]
    have hm : e m ∈ compactJacquetObtuseSet B ↔ m ∈ compactJacquetObtuseSet B := by
      change (fun i => determinant ((e m) i)) ∈ compactJacquetObtuseDeterminants B ↔ _
      rw [hdet]
      rfl
    by_cases h : m ∈ compactJacquetObtuseSet B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hm.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hm.mp h)]
  let K_M := Subgroup.comap (B.leviEmbedding F.Carrier) K
  have hcompact : IsCompact (K_M : Set (B.Levi F.Carrier)) := by
    convert (leviIntegralCompacts F.Carrier B).isCompact using 1
    rw [coe_leviIntegralCompacts]
    ext m
    exact leviEmbedding_mem_integralGL_iff B m
  have hmod : Distribution.renardModular l = 1 :=
    (Distribution.RenardModular.regularity (B.Levi F.Carrier)).2.2.2 K_M hcompact l hl
  let χ := (kappaDeterminantCharacter κ (n + 1)).comp (B.leviEmbedding F.Carrier)
  have hχ : (χ l : ℂ) = 1 := by
    change ((kappaDeterminantCharacter κ (n + 1) (B.leviEmbedding F.Carrier l)) : ℂ) = 1
    rw [coe_kappaDeterminantCharacter, hκK _ hl, Circle.coe_one]
  have hcov := twistedDistribution_kappaConjugation (orbitalDescentLeviHaar F.Carrier B)
    (χ := χ) (hρ := hJ)
    (kappaNormalizedJacquetEnd_covariance B hA (LocalFieldData.leviModulus T B) l) (cut B ψ)
  change D B hJ (Hecke.TestFunction.pullback e (cut B ψ)) = _ at hcov
  change D B hJ (cut B (Hecke.TestFunction.pullback e ψ)) = D B hJ (cut B ψ)
  rw [hcut, hcov, hmod, hχ, NNReal.coe_one, Complex.ofReal_one, one_mul, one_mul]

local instance : Fintype (BlockShape (n + 1)) := Fintype.ofFinite _

/-- The single-slope twisted trace on a parahoric order slice decomposes into
obtuse normalized Jacquet traces on external products of block slices. -/
def ParahoricOrderSliceCompactJacquetTraceStatement : Prop :=
  Continuous κ →
  (∀ k ∈ K, κ (determinant k) = 1) →
  ∀ (hJ : ∀ B, IsAdmissible (ρJ B))
    (Θ : ∀ B : BlockShape (n + 1), B.Levi F.Carrier → ℂ),
    (∀ B, IsTwistedCharacterFunction (ρJ B) (hJ B) (AJ B) (Θ B)) →
    (∀ B : BlockShape (n + 1), IsFiniteLength (_root_.MonoidAlgebra ℂ (B.Levi F.Carrier))
      (ρJ B).asModule) →
    ∀ (μ : Measure G) [μ.IsHaarMeasure],
      μ (K : Set G) = 1 →
      ∀ {π : 𝒪[F.Carrier]}, Irreducible π →
        ∀ (C : BlockShape (n + 1)) (a : F.Carrierˣ),
          twistedDistribution μ ρ hρ A
              (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen n)
                (parahoricOrderSliceTest C a)) =
            ∑ B : BlockShape (n + 1), (-1 : ℂ) ^ B.cuts.card *
              ∑ w : MinimalRepresentatives B C,
                ∑ d ∈ parahoricOrderSliceObtuseOrders B ((T).ord (a : F.Carrier)),
                  parahoricOrderSliceOrderWeight B (T).residueCardinality (fun i => (d i).val) *
                    D B (hJ B) (parahoricOrderSliceLeviTensor B C w (fun i => (d i).val))

set_option maxHeartbeats 850000 in
theorem parahoricOrderSliceCompactJacquetTrace :
    ParahoricOrderSliceCompactJacquetTraceStatement F ρ hρ κ A hA := by
  intro hcont hκK hJ Θ hΘ hlen μ _ hμ π hπ C a
  rw [compactJacquetTraceFormula F ρ hρ κ hcont A hA hJ Θ hΘ hlen μ hμ, tsum_fintype]
  refine Finset.sum_congr rfl fun B _ => congrArg (fun z => (-1 : ℂ) ^ B.cuts.card * z) ?_
  rw [parabolicConstantTerm_eq_of_trivial_on_compact F κ hcont hκK B]
  exact distribution_obtuse_constantTerm_parahoricOrderSlice B C hπ a (D B (hJ B))
    (obtuseTwistedDistribution_compactConjugation F ρ κ A hA hκK B (hJ B))

end Langlands.BaseChange
