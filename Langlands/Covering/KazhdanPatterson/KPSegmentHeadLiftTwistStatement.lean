import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftExponentStatement

/-! # Real twists of a lift to a segment head -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

attribute [local instance] trivialCoefficientAction

/-- The twist identity used in Zou's proof of Proposition 3.14 (3), for any lift
of a genuine representation to a segment head and any real twist. -/
def KPSegmentHeadLiftTwistStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    ∀ (Δ : Segment.{0, 0} T)
      (K : CentralTwoCocycle (GeneralLinear Δ.degree F) (rootsOfUnity n F)),
      let G := K.pointwiseMul (determinantTwist H c)
      ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
        (ρ : KPGenuineSmoothRep.{0, 0} G D.topology ε)
        (π₀ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)),
        IsSegmentHead T Δ π₀ →
        IsKPCharacterLift hn K H c D ε (letI := D.topology; ρ.obj.representation) π₀.representation →
        ∀ (t : ℝ) (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)),
          IsSegmentHead T (Δ.twist ((n : ℝ) * t)) π →
          IsKPCharacterLift hn K H c D ε
            (letI := D.topology;
              ((kpRealPowerTwist (inl G) (projection G) D.continuous_projection
                (projection_inl G) ε t).obj ρ).obj.representation) π.representation

end Langlands.KazhdanPatterson
