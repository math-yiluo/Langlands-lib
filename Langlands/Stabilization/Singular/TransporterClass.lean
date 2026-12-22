import Langlands.Stabilization.Singular.AdelicCentre

/-! # The class of the geometric transporter in nonabelian cohomology -/

noncomputable section

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme Global Elliptic Endoscopy
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type} [Field F] [NumberField F]
  {D G I : GroupScheme (Spec (CommRingCat.of F))}

local notation "Ω" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "B" => (AlgebraicClosure F ⊗[F] Adeles F)
local notation "act" => TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F)

/-- Coordinates with the embedding of the reference centralizer fixed.
The image of `i` is the full stabilizer in `D` over the geometric adeles. -/
structure TransporterChart (d : D ⟶ G) (y : Lie.AffinePoints G Ω)
    (I : GroupScheme (Spec (CommRingCat.of F))) where
  i : OverAdeles F I →* OverAdeles F D
  injective : Function.Injective i
  image : ∀ x : OverAdeles F D,
    let b := D.affinePointsTarget d (CommAlgCat.of F B)
    x ∈ i.range ↔ b x * geometricDiagonal F G y * (b x)⁻¹ = geometricDiagonal F G y
  diagonal : ∀ t, i t ∈ (geometricDiagonal F D).range ↔ t ∈ (geometricDiagonal F I).range

namespace TransporterChart

variable {d : D ⟶ G} {y : Lie.AffinePoints G (AlgebraicClosure F)}
  (c : TransporterChart d y I)

/-- The two discrepancies at `σ` are realized by the same geometric element. -/
def IsLift (σ : Γ) (u : OverAdeles F D) : Prop :=
  let b := D.affinePointsTarget d (CommAlgCat.of F B)
  u ∈ (geometricDiagonal F D).range ∧
  act G σ (geometricDiagonal F G y) = b u * geometricDiagonal F G y * (b u)⁻¹ ∧
  ∀ t, act D σ (c.i t) = u * c.i (act I σ t) * u⁻¹

/-- The transporter condition at a fixed embedding of the centralizer. -/
def Transports (d : D ⟶ G) (y : Lie.AffinePoints G Ω) (γA : AdelicGroupPoints F G)
    (g : OverAdeles F D) : Prop :=
  let b := D.affinePointsTarget d (CommAlgCat.of F B)
  b g * TensorGaloisPoint.extend F Ω (Adeles F) G γA * (b g)⁻¹ = geometricDiagonal F G y

/-- Class of the torsor in §6.2, with right action by inverse left multiplication. -/
def HasClass (γA : AdelicGroupPoints F G) (a : AdelicCentreH1 F I) : Prop :=
  ∃ (g : OverAdeles F D) (z : TwistedConjugacy.Cocycle Γ (AdelicCentreQuotient F I))
    (hz : IsLocallyConstant z.val),
    Transports d y γA g ∧ LocalDuality.lcClass z hz = a ∧
    ∀ σ, ∃ (u : OverAdeles F D) (t : OverAdeles F I),
      c.IsLift σ u ∧ c.i t = g * (act D σ g)⁻¹ * u ∧ centreProjection F I t = z.val σ

end TransporterChart

/-- Existence and uniqueness in the fixed chart and the diagonal image criterion
for rational conjugacy under the simply connected group. -/
def TransporterClassStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {D G I : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ G} {y : Lie.AffinePoints G (AlgebraicClosure F)} (c : TransporterChart d y I),
    IsSimplyConnected D → IsConnectedReductive G →
    (∃ u : Gal(AlgebraicClosure F/F) → OverAdeles F D,
      IsLocallyConstant u ∧ ∀ σ, c.IsLift σ (u σ)) →
    ∀ γA : AdelicGroupPoints F G, (∃ g, TransporterChart.Transports d y γA g) →
      (∃! a, c.HasClass γA a) ∧
      ∀ a, c.HasClass γA a → (a ∈ Set.range (diagonalH1 F I) ↔
        ∃ (h : AdelicGroupPoints F D) (x : SectionPoints F G),
          let b := D.affinePointsTarget d (CommAlgCat.of F (Adeles F))
          b h * γA * (b h)⁻¹ = extendSection F G (Adeles F) x)

end Langlands.Stabilization.Singular
