import Langlands.Stabilization.Local.CompactTheta

/-! # Extending compact theta to almost compact orbital classes -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local
open HarmonicAnalysis HarishChandraSchwartz HeightChart

universe u v w t r s k

/-- A group and its height and orbital charts, for families indexed by Levis. -/
structure LeviChart where
  G : Type u
  [group : Group G]
  [top : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [haus : T2Space G]
  [lc : LocallyCompactSpace G]
  [td : TotallyDisconnectedSpace G]
  A : Type v
  [add : AddCommGroup A]
  height : HeightChart G A
  Index : Type w
  orb : OrbitalChart height Index

attribute [instance] LeviChart.group LeviChart.top LeviChart.topGroup LeviChart.haus
  LeviChart.lc LeviChart.td LeviChart.add

namespace LeviChart

variable (M : LeviChart.{u,v,w}) (G : LeviChart.{t,r,s})

/-- A common output level for all inputs at a given level. The representative
in the conclusion may be almost compact. -/
def UniformAlmostLevel (T : SchwartzBruhat G.G →ₗ[ℂ] M.orb.almost.Q) : Prop :=
  ∀ K : CompactOpenSubgroup G.G, ∃ L : CompactOpenSubgroup M.G,
    ∀ f : SchwartzBruhat G.G, IsBiInvariant K.toSubgroup f →
      ∃ g : M.height.ac, IsBiInvariant L.toSubgroup g.val ∧ M.orb.almost.classOf g = T f

/-- Compatibility of a compact-input map with ambient height multipliers. -/
def AlmostHeight (p : M.A → G.A) (T : SchwartzBruhat G.G →ₗ[ℂ] M.orb.almost.Q) : Prop :=
  ∀ f b (i : M.Index), M.orb.almost.eval i (T (G.height.compactCut b f)) =
    b (p (M.orb.ht i)) * M.orb.almost.eval i (T f)

/-- Extension on the orbital quotient, characterized by agreement on compact
classes and compatibility with all height multipliers. -/
def ExtendsTheta (p : M.A → G.A) (T : G.orb.compact.Q →ₗ[ℂ] M.orb.almost.Q)
    (U : G.orb.almost.Q →ₗ[ℂ] M.orb.almost.Q) : Prop :=
  (∀ x, U (G.orb.ofCompact x) = T x) ∧
  ∀ (f : G.height.ac) (b : G.A → ℂ) (g : G.height.ac), g.val = G.height.cut b f.val →
    ∀ i : M.Index, M.orb.almost.eval i (U (G.orb.almost.classOf g)) =
      b (p (M.orb.ht i)) * M.orb.almost.eval i (U (G.orb.almost.classOf f))

/-- At each target orbit the extension reads only the projected height
component of its input. -/
def ExtensionStatement : Prop :=
  ∀ (M : LeviChart.{u,v,w}) (G : LeviChart.{t,r,s}) (p : M.A → G.A)
    (T : G.orb.compact.Q →ₗ[ℂ] M.orb.almost.Q),
    M.UniformAlmostLevel G (T.comp G.orb.compact.classOf) →
    M.AlmostHeight G p (T.comp G.orb.compact.classOf) →
    (∃! U, M.ExtendsTheta G p T U) ∧
    ∀ U, M.ExtendsTheta G p T U → ∀ x (i : M.Index),
      M.orb.almost.eval i (U x) = M.orb.almost.eval i (T (G.orb.component (p (M.orb.ht i)) x))

/-- Propagation of level and height control through VIII.1.5(1). -/
def RecursionExtensionStatement : Prop :=
  ∀ (M : LeviChart.{u,v,w}) {ι : Type k} [PartialOrder ι] [Fintype ι]
    (P : ι → LeviChart.{t,r,s}) (C : CompactSystem (fun i => (P i).orb.compact))
    (φ : ∀ i, SchwartzBruhat (P i).G →ₗ[ℂ] M.orb.almost.Q)
    (θ : CompactSystem.Row (fun i => (P i).orb.compact) M.orb.almost.Q), C.Recursion φ θ →
    ∀ (p : ∀ i, M.A → (P i).A) (q : ∀ i j, (P i).A → (P j).A),
    (∀ i j, i < j → ∀ y, q i j (p i y) = p j y) →
    (∀ j, M.UniformAlmostLevel (P j) (φ j) ∧ M.AlmostHeight (P j) (p j) (φ j)) →
    (∀ i j, i < j → (P i).orb.UniformLevel (C.cφ i j) ∧
      (P i).orb.RespectsHeight (P j).height (q i j) (C.cφ i j)) →
    ∀ j, M.UniformAlmostLevel (P j) ((θ j).comp (P j).orb.compact.classOf) ∧
      M.AlmostHeight (P j) (p j) ((θ j).comp (P j).orb.compact.classOf) ∧
      ∃! U, M.ExtendsTheta (P j) (p j) (θ j) U

def CompactThetaExtensionStatement : Prop :=
  ExtensionStatement.{u,v,w,t,r,s} ∧ RecursionExtensionStatement.{u,v,w,t,r,s,k}

end LeviChart
end Langlands.Stabilization.Local
