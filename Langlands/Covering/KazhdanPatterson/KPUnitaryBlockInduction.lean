import Langlands.Covering.KazhdanPatterson.KPComposedPowerTwist
import Langlands.Covering.KazhdanPatterson.KPSquareIntegrableProductTemperedProof
import Langlands.Representation.Twist.UnitaryModCenterProof

/-! # Temperedness along unitary characters of block determinant powers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory MeasureTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- The irreducibility and square-integrability hypotheses on one factor in
`KPSquareIntegrableProductTemperedStatement`. -/
def KPDiscreteBlockFactor {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {s n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (π : KPGenuineSmoothRep.{0, 0} σ D.topology ε) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  π.obj.IsIrreducible ∧
    ∀ (μ : Measure Q) [μ.IsHaarMeasure], π.obj.IsSquareIntegrableModuloCenter μ

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Normalized induction stays tempered when a metaplectic tensor product of discrete
factors is twisted by any unitary character of the block determinant power values. -/
theorem tempered_unitaryBlockInduction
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
      (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        (G r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (τ : KPGenuineLeviSmoothRep.{0, 0} (G r) (D r).topology ε B),
      (∀ i, KPDiscreteBlockFactor (G (B.size i)) (D (B.size i)) ε (π i)) →
      IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m hA
        (fun i => D (B.size i)) hB π ω τ →
      ∀ (a : Fin B.length → ℝ) (u : ℂˣ →* ℂˣ), (∀ z, ‖(u z : ℂ)‖ = 1) →
      letI := (D r).topology
      let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
      letI : MeasurableSpace Q := borel Q
      let X := (coveredLeviBlockComposedPowerTwist.{0,0,0} B (G r) (D r) ε a u).obj τ
      ∀ (μ : Measure Q) [μ.IsHaarMeasure], IsTemperedModCenter
        ((kpNormalizedInduction (G r) (D r) hn ε B).obj X).obj.representation μ := by
  intro K G D ε r B hB π ω m τ hπ hτ a u hu
  let := (D r).topology
  let κ := fun i => K (B.size i)
  let Dᵢ := fun i => D (B.size i)
  have ht := hτ.blockComposedPowerTwist B (G r) (D r) ε n hn κ H c m hA Dᵢ hB π a u ω τ
  refine kpSquareIntegrableProductTempered F n hζ hn hA H hH c hc ψ hψ D ε r B hB
    (kpBlockComposedPowerTwist B ε κ H c Dᵢ π a u) _ _ ?_ ⟨m, _, ht, ⟨Iso.refl _⟩⟩
  intro i
  let := (Dᵢ i).topology
  let := (Dᵢ i).isTopologicalGroup
  let χ := u.comp (kpRealPowerCharacter (projection (G (B.size i))) (a i))
  have ho : IsOpen (χ.ker : Set (G (B.size i)).Extension) := isOpen_ker_postcompose u _
    (isOpen_ker_kpRealPowerCharacter _ (Dᵢ i).continuous_projection (a i))
  have hunit : ∀ x, ‖(χ x : ℂ)‖ = 1 := fun _ => hu _
  refine ⟨(SmoothRep.isIrreducible_twist_iff χ ho (π i).obj).mpr (hπ i).1, ?_⟩
  intro μ _
  obtain ⟨z, hz⟩ := (hπ i).2 μ
  refine ⟨z.unitaryTwist χ ho hunit, ?_⟩
  intro ℓ v
  rw [z.coefficientNorm_unitaryTwist χ ho hunit]
  exact hz (smoothContragredientTwistEquiv χ (π i).obj.representation ho ℓ) v

end Langlands.KazhdanPatterson
