import Langlands.Covering.KazhdanPatterson.KPSegmentContragredient
import Langlands.Covering.KazhdanPatterson.KPSegmentRepresentation
import Langlands.Covering.KazhdanPatterson.SteinbergPushout
import Langlands.KTheory.HilbertNormResiduePairing

/-! # Contragredients of the standard product and constituents of a segment -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- For a cuspidal segment, its smooth contragredient presentation is cuspidal
with the same reducibility exponent. The duality formulas in Proposition 7.2
identify the dual of the ascending product with the descending product of the
dual segment and take the socle and cosocle to the corresponding constituents of
the dual segment. All duals use the inverse coefficient and central characters. -/
def KPSegmentContragredientFormulas
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) : Prop :=
  let Δv := Δ.val.contragredient
  let r := Δ.val.degree
  let σ := (K r).pointwiseMul (determinantTwist H c)
  let B := Δ.val.shape
  let κ := fun i : Fin B.length => K (B.size i)
  let Dᵢ := fun i : Fin B.length => D (B.size i)
  (∃ Ξ : KPCuspidalSegment.{u, u} hn hA K H c D ε.inverse, Ξ.val = Δv) ∧
    ∀ ω : Subgroup.center σ.Extension →* ℂˣ,
      letI := (D r).topology
      letI := (D r).isTopologicalGroup
      -- The dual of the ascending induction realizes the reverse product for `Δv`.
      (∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
          (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
        (τ : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε B),
        IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA Dᵢ Δ.val.length_pos
          Δ.val.factors ω τ →
        ∃ τv : KPGenuineLeviSmoothRep.{u, u} σ (D r).topology ε.inverse B,
          IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε.inverse κ H c m hA Dᵢ
            Δ.val.length_pos Δv.factorsDown ω⁻¹ τv ∧
          Nonempty (((kpNormalizedInduction σ (D r) hn ε B).obj τ).contragredient ≅
            (kpNormalizedInduction σ (D r) hn ε.inverse B).obj τv)) ∧
      (∀ Z : KPGenuineSmoothRep.{u, u} σ (D r).topology ε,
        IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z →
        IsKPSegmentSocle hn hA K H c D ε.inverse Δv ω⁻¹ Z.contragredient) ∧
      (∀ L : KPGenuineSmoothRep.{u, u} σ (D r).topology ε,
        IsKPSegmentHead hn hA K H c D ε Δ.val ω L →
        IsKPSegmentHead hn hA K H c D ε.inverse Δv ω⁻¹ L.contragredient)

/-- The contragredient formulas of Kaplan, Lapid and Zou, Proposition 7.2,
on the Kazhdan–Patterson family of covers. -/
def KPSegmentContragredientStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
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
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε),
      KPSegmentContragredientFormulas hn hA K H c D ε Δ

end Langlands.KazhdanPatterson
