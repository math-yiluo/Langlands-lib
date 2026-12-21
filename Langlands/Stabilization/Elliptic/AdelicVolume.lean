import Langlands.Stabilization.Elliptic.KottwitzBoundary
import Langlands.Global.AdelicCharacterLog
import Langlands.Global.AdelicGroupHaarMeasure

/-! # Haar measures and covolumes on the norm-one rational quotient -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Global Global.AdelicGroupPoints GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Haar measures on the group and its norm-one subgroup related by Lebesgue
measure in coordinates from an integral basis of rational characters. -/
structure AdelicVolume (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) where
  [affine : IsAffine G.X.left]
  [finiteType : LocallyOfFiniteType G.X.hom]
  full : Measure (AdelicGroupPoints F G)
  haar : full.IsHaarMeasure
  normOne : Measure (normOneSubgroup F G)
  haarOne : normOne.IsHaarMeasure
  rank : ℕ
  basis : Module.Basis (Fin rank) ℤ (rationalCharacters G)
  lift : (Fin rank → ℝ) → AdelicGroupPoints F G
  continuous : Continuous lift
  coordinates : ∀ v i, dualEval F G (basis i) (characterLog F G (lift v)) = v i
  product : full = ((volume : Measure (Fin rank → ℝ)).prod normOne).map
    (fun p => lift p.1 * p.2.val)

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Quotient by the rational subgroup with counting measure. -/
def AdelicVolume.quotient (m : AdelicVolume F G) : Measure (NormOneRationalQuotient F G) :=
  letI := m.affine
  letI := m.finiteType
  LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
    (isDiscrete_rationalNormOneSubgroup F G) m.normOne

/-- The real mass of `G(F) ∖ G(𝔸)¹`. -/
def AdelicVolume.covolume (m : AdelicVolume F G) : ℝ := m.quotient.real Set.univ

/-- The equality supplied by Ono's theorem when the centralizer measure is Tamagawa. -/
def OnoVolume (a : Choice F G) (m : AdelicVolume F a.torus.toGrp) : Prop :=
  m.covolume = (Coefficient.tauOne (torusAction a) (torusAction_open a) : ℝ)

/-- The equality supplied by the Tamagawa number theorem for a connected
reductive group, in coordinates at a maximal torus. -/
def KottwitzVolume (a : Choice F G) (m : AdelicVolume F G) : Prop :=
  m.covolume = (Coefficient.tauOne (centreAction a) (centreAction_open a) : ℝ)

/-- Existence, finiteness and scaling of the measures used in the regular term. -/
def AdelicVolumeStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G →
    (∀ dg : Measure (AdelicGroupPoints F G), dg.IsHaarMeasure →
      ∃ m : AdelicVolume F G, m.full = dg) ∧
    (∀ m : AdelicVolume F G, IsFiniteMeasure m.quotient ∧ 0 < m.covolume) ∧
    (∀ m n : AdelicVolume F G, ∀ c : ℝ, 0 < c →
      (n.full = ENNReal.ofReal c • m.full ↔ n.covolume = c * m.covolume)) ∧
    ∀ v : ℝ, 0 < v → ∃ m : AdelicVolume F G, m.covolume = v

end Langlands.Stabilization.Elliptic
