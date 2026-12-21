import Langlands.Stabilization.Local.AlmostCompact
import Langlands.Endoscopy.SimultaneousTransfer

/-! # Extension from compact tests to almost compact orbital classes -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local
open HarmonicAnalysis HarishChandraSchwartz Endoscopy.SimultaneousTransfer HeightChart

universe u v w t r

variable {M : Type u} [Group M] [TopologicalSpace M] {B : Type v} [AddCommGroup B]

/-- Orbital forms in a height chart, with their support property under cutoffs. -/
structure OrbitalChart (D : HeightChart M B) (ι : Type w) where
  haar : HaarFrame.{u}
  ht : ι → B
  value : ι → Distribution M
  atHeight : ∀ i b f, value i (D.compactCut b f) = b (ht i) * value i f

namespace OrbitalChart

variable {D : HeightChart M B} {ι : Type w} (O : OrbitalChart D ι)

abbrev compact : Tests.{u,w} where
  Test := SchwartzBruhat M
  haar := O.haar
  Index := ι
  orbital := O.value

variable [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M]
    [TotallyDisconnectedSpace M]

/-- Compute each orbital integral on the single compact component it meets. -/
abbrev almost : Tests.{u,w} where
  Test := D.ac
  haar := O.haar
  Index := ι
  orbital i := (O.value i).comp (D.slice (O.ht i))

/-- Inclusion in the almost compact orbital quotient. -/
def ofCompact : O.compact.Q →ₗ[ℂ] O.almost.Q :=
  O.compact.kernel.mapQ O.almost.kernel D.includeTest (by
    intro f hf
    rw [Tests.kernel, Submodule.mem_iInf] at hf
    erw [Submodule.mem_comap, Tests.kernel, Submodule.mem_iInf]
    intro i
    have hz : O.value i f = 0 := hf i
    change O.value i (D.compactCut (point (O.ht i)) f) = 0
    rw [O.atHeight, hz, mul_zero])

/-- The compact orbital class of a height slice of an almost compact class. -/
def component (y : B) : O.almost.Q →ₗ[ℂ] O.compact.Q :=
  O.almost.kernel.mapQ O.compact.kernel (D.slice y) (by
    intro f hf
    rw [Tests.kernel, Submodule.mem_iInf] at hf
    erw [Submodule.mem_comap, Tests.kernel, Submodule.mem_iInf]
    intro i
    change O.value i (D.slice y f) = 0
    by_cases h : O.ht i = y
    · subst y
      exact hf i
    have e : D.compactCut (point y) (D.slice y f) = D.slice y f := by
      apply Subtype.ext
      funext g
      change point y (D.height g) * (point y (D.height g) * f.val g) =
        point y (D.height g) * f.val g
      by_cases hg : D.height g = y <;> simp [point, hg]
    rw [← e, O.atHeight]
    simp [point, h])

variable {G : Type t} [Group G] [TopologicalSpace G] {A : Type r} [AddCommGroup A]

/-- Control of representatives in the target by the input level alone. -/
def UniformLevel (T : SchwartzBruhat G →ₗ[ℂ] O.compact.Q) : Prop :=
  ∀ K : CompactOpenSubgroup G, ∃ L : CompactOpenSubgroup M,
    ∀ f : SchwartzBruhat G, IsBiInvariant K.toSubgroup f →
      ∃ φ : SchwartzBruhat M, IsBiInvariant L.toSubgroup φ ∧ O.compact.classOf φ = T f

/-- The multiplier law on compact tests, in orbital coordinates. -/
def RespectsHeight (C : HeightChart G A) (p : B → A)
    (T : SchwartzBruhat G →ₗ[ℂ] O.compact.Q) : Prop :=
  ∀ f b (i : ι), O.compact.eval i (T (C.compactCut b f)) =
    b (p (O.ht i)) * O.compact.eval i (T f)

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G]

/-- Agreement on compact tests and commutation with every ambient height multiplier. -/
def IsExtension (C : HeightChart G A) (p : B → A)
    (T : SchwartzBruhat G →ₗ[ℂ] O.compact.Q) (U : C.ac →ₗ[ℂ] O.almost.Q) : Prop :=
  (∀ f : SchwartzBruhat G, U (C.includeTest f) = O.ofCompact (T f)) ∧
  ∀ (f : C.ac) (b : A → ℂ) (g : C.ac), g.val = C.cut b f.val →
    ∀ i : ι, O.almost.eval i (U g) = b (p (O.ht i)) * O.almost.eval i (U f)

/-- The extension step in VIII.1.4(6), with a projection from Levi heights to
ambient heights and the level hypothesis from the proof of VIII.1.3. -/
def OrbitalExtensionStatement : Prop :=
  ∀ {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {B : Type v} [AddCommGroup B] {D : HeightChart M B} {ι : Type w} (O : OrbitalChart D ι),
    Function.Injective O.ofCompact ∧
    (∀ x y (i : ι), O.compact.eval i (O.component y x) =
      point y (O.ht i) * O.almost.eval i x) ∧
    ∀ {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      {A : Type r} [AddCommGroup A] (C : HeightChart G A) (p : B → A)
      (T : SchwartzBruhat G →ₗ[ℂ] O.compact.Q), O.UniformLevel T → O.RespectsHeight C p T →
      ∃! U : C.ac →ₗ[ℂ] O.almost.Q, O.IsExtension C p T U

end OrbitalChart
end Langlands.Stabilization.Local
