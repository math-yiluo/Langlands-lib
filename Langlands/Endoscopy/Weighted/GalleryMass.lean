import Langlands.Endoscopy.Weighted.ParabolicMass
import Langlands.Endoscopy.Weighted.RankOneLimit

/-! # Successive Iwasawa height ratios in parabolic orbit coordinates -/

noncomputable section
open MeasureTheory Filter Topology Langlands.QuotientIntegration Langlands.HarmonicAnalysis
open Langlands.Endoscopy.SimultaneousTransfer
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w z t e r

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type v} [TopologicalSpace X] {M : Type w} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {Y : Type z} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace M Y}
  {A : Subgroup M} {H : Subgroup G}

variable {T : Type t} {l : Filter T} {a : T → ℝ≥0}

/-- Exponentials of a fixed linear form on the Iwasawa heights of a sequence
of chambers. Left translation by a stabilizer element has the same multiplier
in every chamber. -/
structure HeightGallery (H : Subgroup G) where
  length : ℕ
  v : Fin (length + 1) → G → ℝ
  pos : ∀ i g, 0 < v i g
  cont : ∀ i, Continuous (v i)
  equiv : ∀ h : H, ∃ c : ℝ, 0 < c ∧ ∀ i g, v i (h.val * g) = c * v i g

namespace HeightGallery
variable (L : HeightGallery H) (U : ParabolicMotion B C A H l a)

/-- The `i`th height is one on its own radical. The Levi and compact
variables cancel in any ratio in the same coordinates. -/
def adapted (i : Fin (L.length + 1)) : Prop :=
  (∀ n : U.D.P.U, L.v i n.val = 1) ∧
  ∀ m : M, ∃ c : ℝ, 0 < c ∧ ∀ (j : Fin (L.length + 1)) (n : U.D.P.U) (k : U.D.P.K),
    L.v j (U.D.P.i m * (n.val * k.val)) = c * L.v j n.val

/-- Single root data in the parabolic of the earlier chamber. The scalar
correction on the group side is evaluated before the commutator change. -/
def step {F : Type r} [NontriviallyNormedField F] [MeasurableSpace F]
    (i : Fin L.length) (χ : T → F) (d : ℕ) : Prop :=
  L.adapted U i.castSucc ∧ U.locallyFinite ∧ Tendsto χ l (𝓝 1) ∧ (∀ᶠ b in l, χ b ≠ 1) ∧
  ∃ (h : T → LeftQuotient A × U.D.P.U → ℝ) (k : ℕ) (s : ℝ),
    (∀ b, Measurable (h b)) ∧ (d : ℝ) = (k : ℝ) * s ∧
    RankOne.PolynomialRatio F l U.D.l.ν U.D.P.du χ k s h ∧
    ∀ᶠ b in l, ∀ᵐ x ∂U.D.product,
      h b (x.1, (U.D.change (U.p b) (U.hl b) x).2.1) =
        ‖χ b - (χ b)⁻¹‖ ^ d * L.v i.succ x.2.1.val

/-- The last height on the reference radical gives the raw norm in the
reference coordinates on the selected region. -/
def terminal {Z : Type e} (f : LeftQuotient A × U.D.P.U → Z) (K : Set Z)
    (W : T → Z → ℝ) : Prop :=
  L.adapted U 0 ∧ ∀ᶠ b in l, ∀ᵐ x ∂U.D.product,
    let z := f (x.1, (U.D.change (U.p b) (U.hl b) x).2.1)
    z ∈ K → W b z = L.v (Fin.last L.length) x.2.1.val

end HeightGallery

/-- A product along a gallery, including the gallery of length zero. -/
def GalleryMassStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] {X : Type v} [TopologicalSpace X] [T2Space X]
    {M : Type w} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
    [SecondCountableTopology M] {Y : Type z} [TopologicalSpace Y] [T2Space Y]
    {B : TwistedSpace G X} {C : TwistedSpace M Y} {A : Subgroup M} {H : Subgroup G}
    {T : Type t} {l : Filter T} [l.IsCountablyGenerated] {a : T → ℝ≥0}
    (U : ParabolicMotion B C A H l a) (L : HeightGallery H)
    (V : Fin L.length → ParabolicMotion B C A H l a)
    (F : Type r) [NontriviallyNormedField F] [CharZero F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] (χ : Fin L.length → T → F) (d : Fin L.length → ℕ),
    (∀ i, L.step (V i) i (χ i) (d i)) → (∀ i, (V i).D.r.ν = U.D.r.ν) →
    (∀ i b, (V i).D.P.j ((V i).p b) = U.D.P.j (U.p b)) →
    ∀ (Z : Type e) [MeasurableSpace Z] (μ : Measure Z) (f : LeftQuotient A × U.D.P.U → Z),
      MeasurePreserving f U.D.marginal μ → ∀ K : Set Z, MeasurableSet K → 0 < μ K → μ K ≠ ∞ →
      ∀ (W : T → Z → ℝ), (∀ b, Measurable (W b)) → L.terminal U f K W →
      PositiveMass l μ K (fun b z => (∏ i, ‖χ i b - (χ i b)⁻¹‖ ^ d i) * W b z)

end Langlands.Endoscopy.Weighted.Unramified
