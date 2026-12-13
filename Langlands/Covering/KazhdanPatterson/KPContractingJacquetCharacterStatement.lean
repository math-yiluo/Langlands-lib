import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.AllFieldBZ.Representation.Jacquet.Parabolic
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts

/-! # Local Jacquet character comparison along contracting translates -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open NormalizedTwoCocycle.Extension (projection)
open JacquetLanglands (HasCharacterValue IsRegularSemisimple)
open Filter

attribute [local instance] trivialCoefficientAction

/-- Casselman comparison on sufficiently far translates of a fixed regular Levi
point. On the cover this includes existence of the Jacquet character value from
an ambient one. The linear comparison takes both values as inputs. -/
def KPContractingJacquetCharacterStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (r : ℕ) (B : BlockShape r), 0 < B.length →
    ∀ a : Fin B.length → Fˣ,
    StrictMono (fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F)) →
    ∀ x : B.Levi F, (∀ i, IsRegularSemisimple (x i)) →
    let z : B.Levi F := fun i => scalar (a i)
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    (∀ (n : ℕ) [NeZero n] (hn : (n : F) ≠ 0)
        (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
        (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
      letI := D.topology
      haveI := D.isTopologicalGroup
      haveI := D.t2Space
      haveI := D.locallyCompactSpace
      haveI := D.totallyDisconnectedSpace
      haveI : LocallyCompactSpace (leviPreimage B σ) :=
        ((B.isClosed_leviSubgroup F).preimage D.continuous_projection).locallyCompactSpace
      ∀ (L : KPGenuineSmoothRep.{0, 0} σ D.topology ε) (hL : IsAdmissible L.obj.representation),
        let J := (kpNormalizedJacquet σ D hn ε B).obj L
        ∀ᶠ j : ℕ in atTop, ∀ (m : leviPreimage B σ),
          projection σ m.val = B.leviEmbedding F (z ^ j * x) →
          ∀ b : ℂ, HasCharacterValue L.obj.representation hL m.val b →
          ∃ hJ : IsAdmissible J.obj.representation,
            HasCharacterValue J.obj.representation hJ m
              (((T.leviHalfModulus B (z ^ j * x))⁻¹ : ℂˣ) * b : ℂ)) ∧
    (haveI : ∀ i, T2Space (GeneralLinear (B.size i) F) := fun _ =>
       LocalFieldTopology.generalLinear_t2Space F _
     haveI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) := fun _ =>
       LocalFieldTopology.generalLinear_locallyCompactSpace F _
     haveI : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) := fun _ =>
       LocalFieldTopology.generalLinear_totallyDisconnectedSpace F _
     ∀ (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear r F)) (hπ : IsAdmissible π.representation),
       let ρ : Representation ℂ (B.Levi F) (B.JacquetModule π.representation) :=
         T.normalizedJacquet B π.representation
       ∀ hJ : IsAdmissible ρ, ∀ᶠ j : ℕ in atTop, ∀ b d : ℂ,
         HasCharacterValue π.representation hπ (B.leviEmbedding F (z ^ j * x)) b →
         HasCharacterValue ρ hJ (z ^ j * x) d →
         b = (T.leviHalfModulus B (z ^ j * x) : ℂ) * d)

end Langlands.KazhdanPatterson

