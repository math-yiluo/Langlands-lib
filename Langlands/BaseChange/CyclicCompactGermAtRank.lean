import Langlands.BaseChange.CyclicCompactGermExpansion
import Langlands.BaseChange.CyclicInductionCharacter
import Langlands.BaseChange.UnramifiedCyclicIntegers
import Langlands.Group.GL.IwasawaSphericalFunction
import Langlands.LocalField.PadicTowerModuleTopology

/-! # Compact germ expansions at a prescribed positive rank -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke JacquetLanglands MeasureTheory
  QuotientIntegration TraceFormula Unramified ValuativeRel
open BushnellKutzko BushnellKutzko.SplitTypeJacquet RotationCosetTables CyclicSteinbergRotationTrace
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local notation "T" => F.canonicalTopologicalData
local notation "Iwahori" => fun n =>
  J0 F.Carrier (blkOf (BlockShape.singletons n))

/-- The compact orbital expansion at one slope with partition intertwiners
normalized by the signed pairings on the rotation tests. -/
def IsCyclicCompactGermExpansion {n s r b : ℕ} (hN : b * (r * s) = n)
    (hr : 0 < r) (hb : 0 < b) {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
    (κ : F.Carrierˣ →* Circle) (μ : Measure (GeneralLinear n F.Carrier)) [μ.IsHaarMeasure]
    (γ : GeneralLinear n F.Carrier) (ν : Measure (LeftQuotient (glCentralizer γ)))
    (a : ℤ) (c : F.Carrierˣ) (germs : s.Partition → ℂ) : Prop := open Classical in
  let ζ := Circle.toUnits (κ (Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)))
  let P (β : s.Partition) := partitionSteinbergProduct.{u,v} F (partitionBlockShape β) hN hr hb ζ
  let test (α : BlockShape s) :=
    rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) b n hN) (a * (r * s : ℕ))
  ∃ (hP : ∀ β, IsAdmissible (P β)) (A : ∀ _β, Module.End ℂ _),
    (∀ β, IsKappaIntertwiner κ (P β) (A β)) ∧
    (∀ (values : s.Partition → ℂ) (α : BlockShape s),
      ∑ β, values β * twistedDistribution μ (P β) (hP β) (A β) (test α) =
        (-1 : ℂ) ^ ((n : ℤ) * a - a * s) * howeGermShapePairing values α) ∧
    ∀ f : SchwartzBruhat (GeneralLinear n F.Carrier),
      f ∈ TestFunction.biInvariant (Iwahori n) (Iwahori n) →
      kappaOrbitalIntegral κ γ ν f =
        ∑ β, germs β * twistedDistribution μ (P β) (hP β) (A β) (compactSlopeCutoff n c b f)

variable (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]

private theorem exists_cyclicAlgebra_of_unramified [IsGalois F.Carrier E.Carrier]
    (he : (T).ramificationIndex = E.canonicalTopologicalData.ramificationIndex) :
    ∃ σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier,
      IsCyclicAlgebra σ (Module.finrank F.Carrier E.Carrier) := by
  let := E.canonicalTopologicalData.finite_residueField
  let : IsCyclic (E.Carrier ≃ₐ[F.Carrier] E.Carrier) :=
    isCyclic_of_injective (canonicalResidueAut F E) (canonicalResidueAut_injective F E he.symm)
  obtain ⟨σ, hgen⟩ := IsCyclic.exists_generator (α := E.Carrier ≃ₐ[F.Carrier] E.Carrier)
  refine ⟨σ, inferInstance, rfl, inferInstance, ?_, ?_⟩
  · rw [orderOf_eq_card_of_forall_mem_zpowers hgen, IsGalois.card_aut_eq_finrank]
  · intro x hx
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F.Carrier) (E := E.Carrier) x).mpr
    intro τ
    have hσx : σ ∈ MulAction.stabilizer (E.Carrier ≃ₐ[F.Carrier] E.Carrier) x := hx
    exact (Subgroup.zpowers_le.mpr hσx) (hgen τ)

/-- A regular point of the prescribed slope for an unramified Galois
extension has a normalized compact expansion in its given rank. -/
def CyclicCompactGermAtRankStatement : Prop :=
  have := ‹IsScalarTower (Padic p) F.Carrier E.Carrier›;
  ∀ [IsGalois F.Carrier E.Carrier] [MeasurableSpace F.Carrier] [BorelSpace F.Carrier],
    (T).ramificationIndex = E.canonicalTopologicalData.ramificationIndex →
    ∀ (κ : F.Carrierˣ →* Circle), Continuous κ →
      κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
      let r := Module.finrank F.Carrier E.Carrier
      ∀ {n s b : ℕ} (hn : 0 < n) (hN : b * (r * s) = n) {π : 𝒪[F.Carrier]}
        (hπ : Irreducible π) (μF : Measure F.Carrier) [μF.IsAddHaarMeasure],
        μF.real (𝒪[F.Carrier] : Set F.Carrier) = 1 →
        ∀ (μ : Measure (GeneralLinear n F.Carrier)) [μ.IsHaarMeasure],
          μ (standardMaximalCompact F.Carrier n) = 1 →
          ∀ (a : ℤ), Int.gcd (b : ℤ) a = 1 →
            ∀ (c : F.Carrierˣ), (T).ord (c : F.Carrier) = -a →
              ∀ (γ : GeneralLinear n F.Carrier), IsRegularSemisimple γ →
                γ ∈ compactSlopeSet n c b →
                ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
                  (ν : Measure (LeftQuotient (glCentralizer γ))),
                  IsCompatible (glCentralizer γ) μ μγ ν →
                  ∃ germs, IsCyclicCompactGermExpansion.{u,v} F hN Module.finrank_pos
                    (Nat.pos_of_mul_pos_right (hN.symm ▸ hn)) hπ κ μ γ ν a c germs

set_option maxHeartbeats 1300000 in
theorem cyclicCompactGermAtRank : CyclicCompactGermAtRankStatement.{u,v} F E := by
  classical
  intro _ _ _ he κ hκ hker r n s b hn
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ m =>
    intro hN π hπ μF _ hμF μ _ hμ a hcop c hc γ hγ hs μγ _ _ ν hν
    let : IsModuleTopology F.Carrier E.Carrier := PadicField.padicTowerModuleTopology p F E
    obtain ⟨σ, hcyc⟩ := exists_cyclicAlgebra_of_unramified F E he
    have hr : 0 < r := Module.finrank_pos
    have hb : 0 < b := Nat.pos_of_mul_pos_right (hN.symm ▸ hn)
    have hord : FML.ord F.Carrier (π : F.Carrier) = 1 := by
      rw [FML.ord_of_ne_zero F.Carrier (coe_uniformizer_ne_zero hπ)]
      exact_mod_cast ord_coe_of_irreducible F hπ
    have hϖ := PositiveSpherical.isUniformizingElement_of_ord_eq_one
      (π := Units.mk0 (π : F.Carrier) (coe_uniformizer_ne_zero hπ)) hord
    have hq : IsResidueCardinality (F := F.Carrier) (Nat.card (T).ResidueField) := rfl
    obtain ⟨hP, A, hA, htable, hexp⟩ := cyclicCompactGermExpansion.{u,v} F E σ hcyc
      hN hr hb hπ hϖ hord hq κ hκ hker (kappa_eq_one_iff_dvd_order F E κ he hker) μF hμF μ hμ
    obtain ⟨germs, hgerms, _⟩ := hexp a hcop c hc γ hγ hs μγ ν hν
    have ha : IsCoprime a (b : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr
      ((Int.gcd_comm a _).trans hcop)
    exact ⟨germs, hP, A, hA, htable a ha, hgerms⟩

end Langlands.BaseChange
