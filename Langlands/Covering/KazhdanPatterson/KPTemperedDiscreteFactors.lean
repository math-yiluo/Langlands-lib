import Langlands.Covering.KazhdanPatterson.KPTemperedNormalization
import Langlands.Covering.KazhdanPatterson.KPTemperedScalarExtension
import Langlands.Covering.KazhdanPatterson.KPTemperedCorrespondenceReductionStatement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentHilbertFamily
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftRealTwist
import Langlands.AllField.Representation.Classification.SegmentConstituentCentralCharacterProof
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof

/-! # The discrete factors of the tempered correspondence -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open NormalizedTwoCocycle.Extension (projection inl projection_inl)
open MeasureTheory Classification JacquetLanglands

attribute [local instance] trivialCoefficientAction

/-- The irreducible square-integrable factors used by the tempered classification. -/
abbrev KPDiscreteFactor {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    {n r : ℕ} (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (P : KPGenuineSmoothRep.{0,0} G D.topology ε) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  let Q := G.Extension ⧸ Subgroup.center G.Extension
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  P.obj.IsIrreducible ∧ ∀ (μ : Measure Q) [μ.IsHaarMeasure], P.obj.IsSquareIntegrableModuloCenter μ

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (Kₕ s) (determinantTwist H c))

include hH hψ in
theorem kp_discrete_from_linear (hMC : KPMetaplecticCorrespondenceStatement)
    {r : ℕ} (hr : 0 < r) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear r F) V) (ω : Fˣ →* ℂˣ)
    (hi : ρ.IsIrreducible) (hs : IsSquareIntegrable ρ) (hω : HasScalarCharacter ρ scalar ω)
    (hm : ∀ ζ : rootsOfUnity n F, ω ζ = 1) :
    ∃ P : KPGenuineSmoothRep.{0,0} (Gₕ r) (D r).topology ε, KPDiscreteFactor (Gₕ r) (D r) ε P ∧
      letI := (D r).topology
      IsKPCharacterLift hn (Kₕ r) H c (D r) ε P.obj.representation ρ ∧
      ∀ (x : Fˣ) (v : P.obj), P.obj.representation (scalarPowerLift (Gₕ r) n x) v = (ω x : ℂ) • v := by
  let := (D r).topology
  let := (D r).isTopologicalGroup
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear r F)) ρ.asModule
  have hd := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ r
  obtain ⟨ωt, hg, hp, hu⟩ := exists_kp_unitary_center_extension (Gₕ r) hA hd hr ε ω
    (kp_linear_unitary_of_squareIntegrable hs hω) hm
  obtain ⟨P, ⟨hiP, hsP, hωP⟩, hl, -⟩ := (hMC F n hζ hn hA H hH r hr c (hc r) (ψ r)
    (hψ r) (D r) ε ω ωt hg hp).1 V ρ ⟨hi, hs.isEssentiallySquareIntegrable, hω⟩
  let : Nontrivial P.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Gₕ r).Extension)
    P.obj.representation.asModule
  refine ⟨P, ⟨hiP, ?_⟩, hl, fun x v => ?_⟩
  · intro μ hμ
    let Q := (Gₕ r).Extension ⧸ Subgroup.center (Gₕ r).Extension
    let : MeasurableSpace Q := borel Q
    let : BorelSpace Q := ⟨rfl⟩
    exact kp_squareIntegrable_of_unitary_center hr hA P.obj hωP hu (hsP μ)
  · rw [← hp x]
    exact hωP ⟨_, scalarPowerLift_mem_center (Gₕ r) n hA x⟩ v

include hH hψ in
theorem kp_discrete_from_cover (hMC : KPMetaplecticCorrespondenceStatement)
    {r : ℕ} (hr : 0 < r) (P : KPGenuineSmoothRep.{0,0} (Gₕ r) (D r).topology ε) (hs : KPDiscreteFactor (Gₕ r) (D r) ε P) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (GeneralLinear r F) V) (ω : Fˣ →* ℂˣ),
      ρ.IsIrreducible ∧ IsSquareIntegrable ρ ∧ HasScalarCharacter ρ scalar ω ∧
      (∀ ζ : rootsOfUnity n F, ω ζ = 1) ∧
      letI := (D r).topology
      IsKPCharacterLift hn (Kₕ r) H c (D r) ε P.obj.representation ρ ∧
      ∀ (x : Fˣ) (v : P.obj), P.obj.representation (scalarPowerLift (Gₕ r) n x) v = (ω x : ℂ) • v := by
  let := (D r).topology
  let := (D r).isTopologicalGroup
  let Q := (Gₕ r).Extension ⧸ Subgroup.center (Gₕ r).Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  have hi := hs.1
  let : Nontrivial P.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Gₕ r).Extension)
    P.obj.representation.asModule
  obtain ⟨μ, hμ⟩ := kp_exists_haar_centerQuotient (D r)
  obtain ⟨u, -⟩ := hs.2 μ
  have hg (a) : u.character ⟨inl (Gₕ r) a, (Gₕ r).inl_mem_center a⟩ = ε.val a := by
    obtain ⟨v, hv⟩ := exists_ne (0 : P.obj)
    apply Units.ext
    exact smul_left_injective ℂ hv ((u.acts _ v).symm.trans (P.property a v))
  have hd := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ r
  let ω := kpScalarPowerCharacter (Gₕ r) hA hd u.character
  obtain ⟨V, hV, hM, ρ, ⟨hiρ, hsρ, hωρ⟩, hl, -⟩ := (hMC F n hζ hn hA H hH r hr c (hc r) (ψ r)
    (hψ r) (D r) ε ω u.character hg (fun _ => rfl)).2 P
    ⟨hi, fun μ _ => (hs.2 μ).isEssentiallySquareIntegrableModuloCenter, u.acts⟩
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear r F)) ρ.asModule
  exact ⟨V, hV, hM, ρ, ω, hiρ, kp_linear_squareIntegrable_of_unitary hr hsρ hωρ
    (fun x => u.norm_eq_one ⟨_, scalarPowerLift_mem_center (Gₕ r) n hA x⟩), hωρ,
    kpScalarPowerCharacter_roots (Gₕ r) hA hd u.character, hl,
    fun x v => u.acts ⟨_, scalarPowerLift_mem_center (Gₕ r) n hA x⟩ v⟩

end Langlands.KazhdanPatterson
