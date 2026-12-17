import Langlands.Endoscopy.Weighted.LieIntegral
import Langlands.Endoscopy.Weighted.StableTower

/-! # Centralizer measures in a stable weighted Lie integral -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open ActionOrbital MeasureTheory QuotientIntegration MulAction
open scoped NNReal

universe u v w i j k s t

/-- Integration data at one parameter. Ambient and real measures are fixed
while the centralizer measures and the associated quotient measures can vary. -/
structure LieSumData (F : Type u) [Field F] where
  L : Type v
  [lie : LieRing L]
  [alg : LieAlgebra F L]
  [dim : FiniteDimensional F L]
  G : Type w
  [grp : Group G]
  [act : MulAction G L]
  [top : TopologicalSpace G]
  [topGrp : IsTopologicalGroup G]
  [compact : LocallyCompactSpace G]
  [meas : MeasurableSpace G]
  [borelG : BorelSpace G]
  dg : Measure G
  [haarG : dg.IsHaarMeasure]
  C : Type k
  [classes : Finite C]
  point : C → L
  closed : ∀ c, IsClosed (stabilizer G (point c) : Set G)
  [quot : ∀ c, MeasurableSpace (LeftQuotient (stabilizer G (point c)))]
  [borelQ : ∀ c, BorelSpace (LeftQuotient (stabilizer G (point c)))]
  U : Set L
  I : Type i
  [parabolics : Finite I]
  V : Type j
  [add : NormedAddCommGroup V]
  [realSpace : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  [measV : MeasurableSpace V]
  [borelV : BorelSpace V]
  μ : Measure V
  [haarV : μ.IsAddHaarMeasure]
  Y : ∀ c, LeftQuotient (stabilizer G (point c)) → I → V

attribute [instance] LieSumData.lie LieSumData.alg LieSumData.dim LieSumData.grp LieSumData.act
  LieSumData.top LieSumData.topGrp LieSumData.compact LieSumData.meas LieSumData.borelG
  LieSumData.haarG LieSumData.classes LieSumData.quot LieSumData.borelQ LieSumData.parabolics
  LieSumData.add LieSumData.realSpace LieSumData.fd LieSumData.measV LieSumData.borelV LieSumData.haarV

namespace LieSumData

variable {F : Type u} [Field F] (D : LieSumData F)

/-- Measures on the rational centralizers and the ambient left quotients,
linked by the quotient integral formula. -/
structure Measures where
  dt : ∀ c, Measure (stabilizer D.G (D.point c))
  [haar : ∀ c, (dt c).IsHaarMeasure]
  [right : ∀ c, (dt c).IsMulRightInvariant]
  ν : ∀ c, Measure (LeftQuotient (stabilizer D.G (D.point c)))
  compatible : ∀ c, IsCompatible (stabilizer D.G (D.point c)) D.dg (dt c) (ν c)

attribute [instance] Measures.haar Measures.right

/-- A change of centralizer measure scales every quotient measure inversely. -/
theorem quotient_scale (m n : D.Measures) {a : ℝ≥0} (ha : 0 < a)
    (h : ∀ c, n.dt c = a • m.dt c) (c : D.C) : n.ν c = a⁻¹ • m.ν c := by
  have he := (m.compatible c).smul_eq_smul (D.closed c) (n.compatible c)
    (one_smul ℝ≥0 D.dg).symm (h c)
  rw [one_smul] at he
  rw [← he, inv_smul_smul₀ ha.ne']

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The normalized class sum for the unit of the specified lattice. -/
def value (m : D.Measures) (weight : D.C → ℂ) : ℂ :=
  lieClassSum F D.G D.point (unitTest D.U) m.ν D.μ D.Y weight

/-- Stabilization starts with the trivial-character class sum at each node. -/
def stableValue {α : Type s} (T : StableTower.{s,t} α) (data : α → LieSumData F)
    (m : ∀ i, (data i).Measures) (i : α) : ℂ :=
  T.stable (fun j => (data j).value (m j) (fun _ => 1)) i

end LieSumData

/-- The same positive multiplier on every centralizer measure contributes its
reciprocal to arbitrary class sums and to the full stable recursion. -/
def StableMeasureStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (a : ℝ≥0), 0 < a →
    (∀ (D : LieSumData.{u,v,w,i,j,k} F) (m n : D.Measures), (∀ c, n.dt c = a • m.dt c) →
      ∀ weight, D.value n weight = (a : ℂ)⁻¹ * D.value m weight) ∧
    ∀ {α : Type s} (T : StableTower.{s,t} α) (data : α → LieSumData.{u,v,w,i,j,k} F)
      (m n : ∀ i, (data i).Measures), (∀ i c, (n i).dt c = a • (m i).dt c) →
      ∀ i, LieSumData.stableValue T data n i = (a : ℂ)⁻¹ * LieSumData.stableValue T data m i

end Langlands.Endoscopy.Weighted
