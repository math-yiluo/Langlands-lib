import Langlands.Endoscopy.Classification.LocalPackets
import Langlands.Endoscopy.EllipticSL2.PadicTransfer

/-! # A nonzero ordered transfer from the symplectic plane -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis LocalField Correspondence EllipticSL2 Packet
open scoped MatrixGroups
set_option autoImplicit false
set_option maxHeartbeats 1600000

universe u v w i g r o a

variable {p : ℕ} [Fact p.Prime]
private local instance (F : PadicField.{0} p) : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
private local instance (F : PadicField.{0} p) : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
private local instance (F : PadicField.{0} p) : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

attribute [local instance] LocalGalois.localNormedField torus_isTopologicalGroup
attribute [local instance high] torusTopology

/-- With the point first and the elliptic torus second, the constant unit tensor
matches a nonzero group test. In these coordinates the empty relation misses a
supported match even on the table's own test spaces. -/
def OrderedUnitMatchStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}
    (d : F.Carrier) [Fact (¬ IsSquare d)] (ψ : NontrivialAdditiveCharacter F) (t : F.Carrierˣ)
    [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) [dt.IsHaarMeasure],
    ∃ c : F.Carrierˣ, c ∉ normSubgroup d ∧ ∃ m : RegularMeasures d c,
      (∀ z hz, CompatibleOrbits μ dt (m z hz)) ∧
      let R := fun (f : SL(2, F.Carrier) → ℂ) (b : Unit × Torus d → ℂ) =>
        Transfers f (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d ψ) t m
          (fun z => b ((), z))
      ∃ (φ : SchwartzBruhat (SL(2, F.Carrier))) (l : SchwartzBruhat Unit)
        (k : SchwartzBruhat (Torus d)),
        φ ≠ 0 ∧ l () = 1 ∧ (∀ z, k z = 1) ∧ R φ (fun y => l y.1 * k y.2) ∧
        (∃ z : Torus d, ∃ hz : z.val.val.im ≠ 0, orbitalDifference (m z hz) φ ≠ 0) ∧
        (¬ ∀ (f : SchwartzBruhat (SL(2, F.Carrier))) (h : SchwartzBruhat Unit)
          (j : SchwartzBruhat (Torus d)), R f (fun y => h y.1 * j y.2) → False) ∧
        ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
          {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
          (x : Key K) (s : A (B.P x).I), B.C.kind (B.P x).group = .symplectic →
          let E := D.E x s
          Subsingleton (B.Y.group E.split.pos.param.group).X →
          ∀ (α : SL(2, F.Carrier) ≃ₜ* (B.group x).X)
            (β : Torus d ≃ₜ* (B.Y.group E.split.neg.param.group).identity.toSubgroup),
            let M := fun (f : B.S.Test (B.P x).group) (h : E.Tests) =>
              R (fun y => f.val (α y)) (fun y => B.S.tensor h.1 h.2 (1, (β y.2).val))
            (∃ (f : B.S.Test (B.P x).group) (h : E.Tests), B.S.Support (B.P x) s f ∧
              (∀ y, f.val (α y) = φ y) ∧
              (∀ z, B.S.tensor h.1 h.2 (1, (β z).val) = 1) ∧ M f h) ∧
            ((∀ f h, ¬ E.Matches f h) →
              ¬ ∀ f h, B.S.Support (B.P x) s f → M f h → E.Matches f h)

end Langlands.Endoscopy.Classification
