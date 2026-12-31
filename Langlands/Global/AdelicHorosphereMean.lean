import Langlands.Global.EisensteinGenericInjectivity.Ray
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.SimplyConnected.Basic
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! # Averages over translates of a maximal unipotent orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme EisensteinGenericInjectivity

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G U : GroupScheme (Spec (CommRingCat.of F))}

/-- For a cocharacter `χ` the `n`th test averages the periodization of the indicator
of `K` on a translated unipotent orbit, allowing an additional compact average on the left. -/
def horosphereCount (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (i : U ⟶ G)
    (du : Measure (AdelicGroupPoints F U)) (S : Set (AdelicGroupPoints F U))
    (ν : Measure (AdelicGroupPoints F G)) (K : Set (AdelicGroupPoints F G)) (n : ℕ) : ℝ :=
  ∫ v, ∫ x in S, (∑' g : rationalSubgroup F G,
    K.indicator (fun _ => (1 : ℝ)) (v⁻¹ * g.val * map F U G i x * (ray F χ 1)⁻¹ ^ n)) ∂du ∂ν

/-- Cesàro equidistribution for expanding maximal unipotent orbits, tested on
compact continuity sets and averaged against any compactly supported probability. -/
def AdelicHorosphereMeanStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {G P U : GroupScheme (Spec (CommRingCat.of F))}, IsSimplyConnected G →
    ∀ (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (j : P ⟶ G) (i : U ⟶ G),
    (Dynamic.parabolic χ).IsRepresentedBy j → IsGeometricBorelSubgroup j →
    (Dynamic.unipotent χ).IsRepresentedBy i →
    ∀ (m : Measure (AdelicGroupPoints F G)) (D : Set (AdelicGroupPoints F G)),
    m.IsHaarMeasure → IsFundamentalDomain (rationalSubgroup F G) D m → 0 < (m D).toReal →
    ∀ (du : Measure (AdelicGroupPoints F U)) (S : Set (AdelicGroupPoints F U)),
    du.IsHaarMeasure → IsFundamentalDomain (rationalSubgroup F U) S du → du S = 1 →
    IsCompact (closure S) →
    ∀ (ν : Measure (AdelicGroupPoints F G)), IsProbabilityMeasure ν →
    (∃ C, IsCompact C ∧ ν Cᶜ = 0) →
    ∀ (K : Set (AdelicGroupPoints F G)), IsCompact K → m (frontier K) = 0 →
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, horosphereCount χ i du S ν K n) / N)
      atTop (𝓝 ((m K).toReal / (m D).toReal))

end Langlands.Global.AdelicGroupPoints
