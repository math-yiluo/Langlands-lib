import Langlands.Covering.KazhdanPatterson.KPUnitaryBlockInduction
import Langlands.Covering.KazhdanPatterson.KPBlockTraceContinuation
import Langlands.Covering.KazhdanPatterson.KPCentralUnitarization
import Langlands.Covering.KazhdanPatterson.KPTemperedNormalization
import Langlands.Covering.KazhdanPatterson.KPChangeLiftCentralCharacter
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.Representation.Character.WeightedTest

/-! # Trace vanishing on products of essentially square-integrable factors -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory MeasureTheory HarmonicAnalysis
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_inl inl)

attribute [local instance] trivialCoefficientAction

section Factor

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {s n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- An irreducible genuine factor that is essentially square-integrable modulo the centre. -/
def KPEssentiallyDiscreteFactor (π : KPGenuineSmoothRep.{0, 0} σ D.topology ε) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  π.obj.IsIrreducible ∧
    ∀ (μ : Measure Q) [μ.IsHaarMeasure], π.obj.IsEssentiallySquareIntegrableModuloCenter μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
theorem KPEssentiallyDiscreteFactor.exists_discrete_twist [NeZero n] [CharZero F]
    (hs : 0 < s) (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (π : KPGenuineSmoothRep.{0, 0} σ D.topology ε)
    (hadm : letI := D.topology; π.obj.IsAdmissible)
    (hπ : KPEssentiallyDiscreteFactor σ D ε π) :
    letI := D.topology
    ∃ a : ℝ, KPDiscreteBlockFactor σ D ε ((kpRealPowerTwist (inl σ) (projection σ)
      D.continuous_projection (projection_inl σ) ε a).obj π) := by
  let := D.topology
  let := D.isTopologicalGroup
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover σ D π.obj hπ.1
  let : π.obj.representation.IsIrreducible := hπ.1
  let : Nontrivial π.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ σ.Extension) π.obj.representation.asModule
  have hopen := SmoothRep.HasCentralCharacter.isOpen_ker (π := π.obj) hχ
  obtain ⟨a, ⟨z⟩⟩ := exists_kpRealPowerCharacter_unitaryCentralCharacter σ D hs hn
    π.obj.representation χ hopen hχ
  let ν := kpRealPowerCharacter (projection σ) a
  have ho := isOpen_ker_kpRealPowerCharacter (projection σ) D.continuous_projection a
  let W := π.obj.twist ν ho
  let : Nontrivial W := inferInstanceAs (Nontrivial π.obj)
  refine ⟨a, (SmoothRep.isIrreducible_twist_iff ν ho π.obj).mpr hπ.1, ?_⟩
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  intro μ _
  exact kp_squareIntegrable_of_unitary_center (G := σ) hs hA W (ω := z.character)
    z.acts z.norm_eq_one (essentiallySquareIntegrableModuloCenter_twist π.obj hadm ν ho μ (hπ.2 μ))

/-- The inverse on character values cancels the real block twist. -/
def kpBlockTwistCancelIso (B : BlockShape s) (a : Fin B.length → ℝ)
    (τ : KPGenuineLeviSmoothRep.{0,0} σ D.topology ε B) :
    letI := D.topology
    (coveredLeviBlockComposedPowerTwist B σ D ε a invMonoidHom).obj
      ((coveredLeviBlockRealPowerTwist B σ D ε a).obj τ) ≅ τ := by
  letI := D.topology
  letI := D.isTopologicalGroup
  let χ := coveredLeviBlockRealPowerCharacter B σ a
  have he : twist (invMonoidHom.comp χ) (twist χ τ.obj.representation) = τ.obj.representation := by
    rw [twist_twist, show invMonoidHom.comp χ * χ = 1 from
      MonoidHom.ext fun x => inv_mul_cancel (χ x), twist_one]
  exact ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq he))

end Factor

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- Tempered trace vanishing implies vanishing on every induced product of
irreducible essentially square-integrable genuine representations. -/
theorem KPTemperedTraceVanishing.discreteProduct
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
      (π : ∀ i : Fin B.length,
        KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
      (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (P : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε),
      (∀ i, KPEssentiallyDiscreteFactor (G (B.size i)) (D (B.size i)) ε (π i)) →
      IsKPInducedProduct hn hA K H c D ε B hB π ω P →
      letI := (D r).topology
      letI := (D r).isTopologicalGroup
      letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
      letI := (D r).locallyCompactSpace
      letI := LocalFieldTopology.generalLinear_t2Space F r
      letI := (D r).t2Space
      letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
      letI := (D r).totallyDisconnectedSpace
      letI : MeasurableSpace (G r).Extension := borel (G r).Extension
      letI : BorelSpace (G r).Extension := ⟨rfl⟩
      ∀ (μ : Measure (G r).Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat (G r).Extension),
        KPTemperedTraceVanishing μ f → ∀ h : P.obj.IsAdmissible,
          Character.distribution μ P.obj.representation h f = 0 := by
  intro K G D ε r B hB π ω P hπ hP
  let := (D r).topology
  let := (D r).isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := (D r).locallyCompactSpace
  let := LocalFieldTopology.generalLinear_t2Space F r
  let := (D r).t2Space
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let := (D r).totallyDisconnectedSpace
  let : MeasurableSpace (G r).Extension := borel (G r).Extension
  let : BorelSpace (G r).Extension := ⟨rfl⟩
  intro μ _ f ht hadm
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  let κ := fun i => K (B.size i)
  let Dᵢ := fun i => D (B.size i)
  have hd (i : Fin B.length) := (hπ i).exists_discrete_twist _ _ ε (B.positive i) hn hA (π i)
    (kpGenuine_isAdmissible_of_isIrreducible' (K := K) (D := D) hn (π i) (hπ i).1)
  choose a ha using hd
  let τ' := (coveredLeviBlockRealPowerTwist B (G r) (D r) ε a).obj τ
  let π' := kpBlockRealPowerTwist B ε κ H c Dᵢ π a
  have hw := hτ.blockRealPowerTwist B (G r) (D r) ε n hn κ H c m hA Dᵢ hB π a ω τ
  have ha' := leviPreimage_isAdmissible_of_isIrreducible (G r) (D r) hn B τ'.obj hw.1
  have hp := tempered_unitaryBlockInduction F n hζ hn hA H hH c hc ψ hψ D ε r B hB π'
    _ m τ' ha hw a
  let j := kpBlockTwistCancelIso (G r) (D r) ε B a τ
  let i := (kpNormalizedInduction (G r) (D r) hn ε B).mapIso j ≪≫ e
  let E := SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso i)
  have h := isAdmissible_of_equiv E.symm hadm
  rw [← Character.distribution_eq_of_equiv μ h hadm E]
  exact ht.blockTwist (G r) (D r) hn B ε τ' a ha' μ f hp invMonoidHom h

end Langlands.KazhdanPatterson
