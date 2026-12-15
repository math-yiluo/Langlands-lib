import Langlands.Analysis.Local.OpenImageKernelWeilData
import Langlands.Analysis.Local.OpenImageWeilFibration
import Langlands.Shimura.PEL.HarrisKottwitzFiniteOrbitDiagonal
import Langlands.Shimura.Unitary.KottwitzSplitChartHeckeIdentification
import Langlands.TraceFormula.SupportedTwistedProduct

/-! # Counting supported orbits for two double cosets -/

noncomputable section
open MeasureTheory Topology TopologicalSpace Set
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal Langlands.Shimura.LevelHecke
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

attribute [local instance] subgroupBorel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The scalar test for one double coset at a level of volume one. -/
def orbitLevelTest (U : CompactOpenLevel G) (g : G) : G → ℂ :=
  complexHeckeFunction (LevelHecke.doubleCoset U g)

theorem orbitLevelTest_continuous (U : CompactOpenLevel G) (g : G) :
    Continuous (orbitLevelTest U g) := by
  have : DiscreteTopology (G ⧸ U.subgroup) := QuotientGroup.discreteTopology U.openSubgroup.isOpen
  let f : LevelHeckeAlgebra ℚ U.subgroup := LevelHecke.doubleCoset U g
  exact (continuous_of_discreteTopology : Continuous fun q : G ⧸ U.subgroup => (f.1 q : ℂ)).comp
    QuotientGroup.continuous_mk

theorem orbitLevelTest_invariant (U : CompactOpenLevel G) (g : G) :
    ∀ k ∈ U.openSubgroup, ∀ l ∈ U.openSubgroup, ∀ x,
      orbitLevelTest U g (k * x * l) = orbitLevelTest U g x := by
  intro k hk l hl x
  unfold orbitLevelTest
  rw [complexHeckeFunction_mul_right _ _ (show l ∈ U.subgroup from hl),
    complexHeckeFunction_mul_left _ (show k ∈ U.subgroup from hk)]

theorem orbitLevelTest_one (U : CompactOpenLevel G) (g x : G) :
    orbitLevelTest U g x ≠ 0 → orbitLevelTest U g x = 1 := by
  classical
  unfold orbitLevelTest complexHeckeFunction LevelHecke.doubleCoset
  rw [heckeElement_apply]
  split <;> simp

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private theorem orbital_finiteness {θ : G →* G} (hθ : Continuous θ) (γ : G)
    {μ : Measure G} [μ.IsHaarMeasure] (I : RegularOrbitalMeasures θ μ {γ}) :
    μ.IsMulRightInvariant ∧ SigmaFinite (I.centralizer ⟨γ, rfl⟩) ∧
      SigmaFinite (I.quotient ⟨γ, rfl⟩) := by
  let H := twistedCentralizer θ γ
  have hH : IsClosed (H : Set G) := isClosed_eq
    (show Continuous (fun x : G => x⁻¹ * γ * θ x) by fun_prop) continuous_const
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  let : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  let : SecondCountableTopology (LeftQuotient H) := (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let : μ.Regular := regular_of_isHaarMeasure μ
  let := I.haar ⟨γ, rfl⟩
  let := I.rightInvariant ⟨γ, rfl⟩
  have hi := I.compatible ⟨γ, rfl⟩
  let := hi.regular
  exact ⟨hi.isMulRightInvariant, inferInstance, inferInstance⟩

variable {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P]
  {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  {τ : AlgebraInvolution ℚ B} {p : ℕ} [Fact p.Prime]
  (θ : P →* P) (γ : G) (δ : P)
local notation "A" => twistedCentralizer (MonoidHom.id G) γ
local notation "C" => twistedCentralizer θ δ

variable (eA : τ.PrimeToPoints p ≃ₜ* A) (eC : τ.Points (BaseField p) ≃ₜ* C)
  (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure P) [ν.IsHaarMeasure]
  (I : RegularOrbitalMeasures (MonoidHom.id G) μ {γ}) (J : RegularOrbitalMeasures θ ν {δ})
  (F : FiniteCentralizerHaar τ p) (Q : FiniteCentralizerQuotient τ F.product)
local notation "Λ" => finiteOrbitDiagonal eA eC

/-- Free supported pairs modulo the rational diagonal contribute the prescribed
finite covolume times the two normalized orbital integrals. -/
theorem card_finiteOrbitDiagonal
    (hθ : Continuous θ) (ha : F.away = (I.centralizer ⟨γ, rfl⟩).map eA.symm)
    (hc : F.atP = (J.centralizer ⟨δ, rfl⟩).map eC.symm)
    (U : CompactOpenLevel G) (V : CompactOpenLevel P)
    (hU : μ (U.subgroup : Set G) = 1) (hV : ν (V.subgroup : Set P) = 1)
    (hVθ : ∀ l ∈ V.subgroup, θ l ∈ V.subgroup) (g : G) (d : P)
    (hfree : ∀ x, ordinaryTwistedTest θ γ δ (orbitLevelTest U g) (orbitLevelTest V d) x ≠ 0 →
      ∀ l : Λ, x⁻¹ * l.val * x ∈ U.openSubgroup.prod V.openSubgroup → l = 1)
    {X : Type*} [Finite X] (e : X ≃ SupportedLevelOrbits Λ (U.openSubgroup.prod V.openSubgroup)
      (ordinaryTwistedTest θ γ δ (orbitLevelTest U g) (orbitLevelTest V d))) :
    (Nat.card X : ℂ) = (Q.covolume : ℂ) *
      orbitalIntegral γ (I.quotient ⟨γ, rfl⟩) (orbitLevelTest U g) *
      twistedOrbitalIntegral θ δ (J.quotient ⟨δ, rfl⟩) (orbitLevelTest V d) := by
  obtain ⟨hμ, hA, hi⟩ := orbital_finiteness (θ := MonoidHom.id G) continuous_id γ I
  obtain ⟨hν, hC, hj⟩ := orbital_finiteness hθ δ J
  let := I.haar ⟨γ, rfl⟩
  let := J.haar ⟨δ, rfl⟩
  let := I.rightInvariant ⟨γ, rfl⟩
  let := J.rightInvariant ⟨δ, rfl⟩
  let := finiteOrbitDiagonal_discrete eA eC F Q
  obtain ⟨η, hη⟩ := compatibleMeasureExists_counting Λ (μ.prod ν)
  obtain ⟨ω, hω, he⟩ := finiteOrbitDiagonal_quotient eA eC F Q _ _ ha hc
  have hfin : ω univ ≠ ∞ := he ▸ Q.finiteMass.ne
  unfold FiniteCentralizerQuotient.covolume
  rw [← he]
  exact card_ordinaryTwistedTest θ γ δ _ _ μ ν _ _ hθ (finiteOrbitDiagonal_le eA eC)
    (I.compatible ⟨γ, rfl⟩) (J.compatible ⟨δ, rfl⟩) hη hω hfin U.openSubgroup V.openSubgroup
    U.isCompact V.isCompact hU hV hVθ _ _ (orbitLevelTest_continuous U g)
    (orbitLevelTest_continuous V d) (orbitLevelTest_invariant U g) (orbitLevelTest_invariant V d)
    (orbitLevelTest_one U g) (orbitLevelTest_one V d) hfree e

end Langlands.Shimura.PEL.KottwitzPointCount
