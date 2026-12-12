import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.Group.GL.ParabolicQuotient
import Langlands.KTheory.HilbertNormResiduePairing

/-! # Character values of metaplectic tensor products on the determinant-power subgroup -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.JacquetLanglands (HasCharacterValue)

attribute [local instance] trivialCoefficientAction

/-- The character consequence of Zou, Corollary 2.4, for a product of full blocks.
At a tuple of lifts with each block determinant an `n`-th power, local character values
of the factors give a local character value on the covered Levi. The multiplier is
`(∏ i, d_F(d_{rᵢ})) / d_F(d_r)`. -/
def KPMetaplecticTensorCharacterStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F),
    (∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length),
    let κ := fun i => K (B.size i)
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) (G r)
        (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (π : ∀ i : Fin B.length,
        KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
      (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (τ : KPGenuineLeviSmoothRep.{0, 0} (G r) (D r).topology ε B),
    (∀ i, letI := (D (B.size i)).topology
      (π i).obj.IsIrreducible) →
    IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε κ H c m hA
      (fun i => D (B.size i)) hB π ω τ →
    letI := (D r).topology
    haveI := (D r).isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := (D r).t2Space
    haveI := (D r).locallyCompactSpace
    haveI := (D r).totallyDisconnectedSpace
    haveI : LocallyCompactSpace (leviPreimage B (G r)) :=
      ((B.isClosed_leviSubgroup F).preimage (D r).continuous_projection).locallyCompactSpace
    ∀ (hπ : ∀ i, letI := (D (B.size i)).topology
        IsAdmissible (π i).obj.representation)
      (hτ : IsAdmissible τ.obj.representation)
      (y : ∀ i, powerFactorPreimage B n κ H c i) (a : Fin B.length → ℂ),
    (∀ i, letI := (D (B.size i)).topology
      haveI := (D (B.size i)).isTopologicalGroup
      haveI := LocalFieldTopology.generalLinear_t2Space F (B.size i)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size i)
      haveI := (D (B.size i)).t2Space
      haveI := (D (B.size i)).locallyCompactSpace
      haveI := (D (B.size i)).totallyDisconnectedSpace
      HasCharacterValue (π i).obj.representation (hπ i)
        (y i : (G (B.size i)).Extension) (a i)) →
    HasCharacterValue τ.obj.representation hτ
      (coveredLeviPowerEquiv B n (G r)
        ((localAmbientPowerPresentation B n κ H c (G r) m hA hB).projection y) :
          leviPreimage B (G r))
      ((((∏ i, kpLocalDegreeFactor F (kpCenterDegree (B.size i) n c)) /
        kpLocalDegreeFactor F (kpCenterDegree r n c) : ℝ) : ℂ) * ∏ i, a i)

end Langlands.KazhdanPatterson
