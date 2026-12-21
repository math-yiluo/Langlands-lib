import Langlands.Endoscopy.Transfer.QuadraticGL2
import Langlands.Endoscopy.EllipticSL2.Transfer

/-! # Restricting the quadratic self-twist orbital integral to determinant one -/

noncomputable section
open scoped MatrixGroups
open Langlands.LocalClassField Langlands.QuotientIntegration Matrix.SpecialLinearGroup MeasureTheory
namespace Langlands.Endoscopy.Transfer.QuadraticGL2
open EllipticSL2 SimultaneousTransfer

variable {F : Type} [Field F] {d : F} {z : Torus d} {u : Fˣ}

/-- One change of basis from the Labesse–Langlands matrix for each rational class. -/
structure Charts (z : Torus d) (u : Fˣ) where
  g : Bool → GL (Fin 2) F
  conj : ∀ i, (g i)⁻¹ * toGL (llEmbed z) * g i = toGL (orbitRep z u i)

abbrev stabilizer (z : Torus d) :=
  (TwistedSpace.ofAut (MulEquiv.refl _)).centralizer (toGL (llEmbed z))

theorem cosets_eq (z : Torus d) (x y : GL (Fin 2) F) :
    leftQuotientMap (stabilizer z) x = leftQuotientMap (stabilizer z) y ↔
      x⁻¹ * toGL (llEmbed z) * x = y⁻¹ * toGL (llEmbed z) * y := by
  change Quotient.mk (QuotientGroup.rightRel (stabilizer z)) x = Quotient.mk _ y ↔ _
  rw [Quotient.eq, QuotientGroup.rightRel_apply]
  change ((y * x⁻¹)⁻¹ * toGL (llEmbed z) * (y * x⁻¹) = toGL (llEmbed z)) ↔ _
  constructor
  · intro h
    calc
      _ = x⁻¹ * ((y * x⁻¹)⁻¹ * toGL (llEmbed z) * (y * x⁻¹)) * x := by rw [h]
      _ = _ := by group
  · intro h
    calc
      _ = x * (y⁻¹ * toGL (llEmbed z) * y) * x⁻¹ := by group
      _ = _ := by rw [← h]; group

theorem Charts.conj_mul (c : Charts z u) (i : Bool) (s : SL(2, F)) :
    (c.g i * toGL s)⁻¹ * toGL (llEmbed z) * (c.g i * toGL s) =
      toGL (s⁻¹ * orbitRep z u i * s) := by
  rw [map_mul, map_mul, map_inv, ← c.conj]
  group

/-- Map the left coset of `s` to the left coset of `gᵢ s`. -/
def Charts.piece (c : Charts z u) (i : Bool) :
    orbitQuotient (orbitRep z u i) → LeftQuotient (stabilizer z) :=
  descend _ (fun s => leftQuotientMap (stabilizer z) (c.g i * toGL s)) (fun k s => by
    rw [cosets_eq, c.conj_mul, c.conj_mul]
    have hk : k.val⁻¹ * orbitRep z u i * k.val = orbitRep z u i := k.property
    congr 1
    calc
      _ = s⁻¹ * (k.val⁻¹ * orbitRep z u i * k.val) * s := by group
      _ = _ := by rw [hk])

/-- The two pieces with their own stabilizers and Borel quotient measures. -/
abbrev Pieces (z : Torus d) (u : Fˣ) := Σ i, orbitQuotient (orbitRep z u i)

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

section Integration
variable [TopologicalSpace F] [IsTopologicalRing F] [SecondCountableTopology F]
  [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)] {dg : Measure (GL (Fin 2) F)}

/-- Counting measure on the two norm classes, with one quotient measure per class. -/
def Split (c : Charts z u) (ν : OrbitMeasures z u) (m : OrbitMeasure dg (stabilizer z)) : Prop :=
  m.ν = (ν false).map (c.piece false) + (ν true).map (c.piece true)

/-- Absolute integrability on the full orbit. -/
def TwistIntegrable [Fact (¬ IsSquare d)] (h : (normSubgroup d).index = 2)
    (m : OrbitMeasure dg (stabilizer z)) (f : GL (Fin 2) F → ℂ) : Prop :=
  Integrable (weightedOrbit (TwistedSpace.ofAut (MulEquiv.refl _)) (toGL (llEmbed z))
    le_rfl (detTwist h) f) m.ν

end Integration

/-- Decomposition of the entire regular orbit and comparison of matching equations. -/
def QuadraticRestrictionStatement : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a : K) [Fact (¬ IsSquare a)]
    (h : (normSubgroup a).index = 2) (b : Kˣ), b ∉ normSubgroup a →
    (∀ (w : Torus a), w.val.val.im ≠ 0 → Nonempty (Charts w b) ∧
      ∀ c : Charts w b, Function.Bijective (fun x : Pieces w b => c.piece x.1 x.2) ∧
        ∀ [TopologicalSpace K] [IsTopologicalRing K] (i : Bool), Continuous (c.piece i)) ∧
    ∀ [TopologicalSpace K] [IsTopologicalRing K] [SecondCountableTopology K]
      [MeasurableSpace (GL (Fin 2) K)] [BorelSpace (GL (Fin 2) K)]
      (dg : Measure (GL (Fin 2) K)) [dg.IsHaarMeasure] (v : AbsoluteValue K ℝ) (L : ℂ)
      (r : (Extension a)ˣ) (t : Kˣ), -r.val.im = (t : K) →
      ∀ (ν : RegularMeasures a b)
        (m : ∀ w : Torus a, w.val.val.im ≠ 0 → OrbitMeasure dg (stabilizer w))
        (f : GL (Fin 2) K → ℂ),
        (∀ w hw, (∃ c : Charts w b, Split c (ν w hw) (m w hw)) ∧ TwistIntegrable h (m w hw) f) →
        let value := fun (w : Torus a) (hw : w.val.val.im ≠ 0) =>
          llFactor v L r w * twistedOrbitalIntegral (MulEquiv.refl _) (toGL (llEmbed w))
            (m w hw) (detTwist h) f
        (∀ w hw, value w hw = normWeight a (t : K) *
          (baseFactor v L w * orbitalDifference (ν w hw) (f ∘ toGL))) ∧
        ∀ g : Torus a → ℂ, Transfers (f ∘ toGL) v L t ν g ↔ ∀ w hw, g w = value w hw

end Langlands.Endoscopy.Transfer.QuadraticGL2
