import Langlands.Endoscopy.Tempered.CosetTransferStatement
import Langlands.Endoscopy.Tempered.RegularRayStatement
import Langlands.Endoscopy.Tempered.PacketOrbitsStatement

/-! # Changing the acting group of the source orbital rows -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis

universe g h k y z f q i o d

/-- Transport the source group, keeping the Lie space fixed. The same
rows work for all orbit tests, regular slices and matching equations. -/
def RowTransportStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {Y : Type y} [TopologicalSpace Y] [MulAction G Y] [MulAction H Y]
    (b : G ≃ₜ* H), μ.map b = ν → (∀ (g : G) (x : Y), b g • x = g • x) →
    ∀ {Q : Type q} (A : Q → OrbitRow μ Y),
    ∃ B : Q → OrbitRow ν Y,
      (∀ a, (B a).value = (A a).value) ∧
      (∀ a f, (B a).sumOn f = (A a).sumOn f) ∧
    ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [AddCommGroup Y] [Module F Y] [IsModuleTopology F Y],
    (∀ {I : Type i} {O : Type o} (D : CharacterGerm.{i,y,o,d} I Y O) a s Δ,
      (A a).RegularSlices D (s : Fˣ) Δ → (B a).RegularSlices D s Δ) ∧
    ∀ {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [MeasurableSpace K] [BorelSpace K] {ρ : Measure K}
      {Z : Type z} [TopologicalSpace Z] [AddCommGroup Z] [Module F Z] [MulAction K Z]
      (C : Q → OrbitRow ρ Z) (e : OpenPartialHomeomorph Y G)
      (e' : OpenPartialHomeomorph Y H) (u : OpenPartialHomeomorph Z K)
      (r t : ℕ) (M : SchwartzBruhat H → SchwartzBruhat K → Prop),
      e.source = e'.source → (∀ x ∈ e.source, e' x = b (e x)) →
      OrbitalNeighborhoods A C F e u r t
        (fun φ => M (Hecke.TestFunction.pullback b.symm.toHomeomorph φ)) →
      OrbitalNeighborhoods B C F e' u r t M

end Langlands.Endoscopy.Tempered
