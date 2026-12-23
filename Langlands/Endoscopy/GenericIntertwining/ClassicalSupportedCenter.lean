import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocks

/-! # Testing the central action only on the support of a cocharacter -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Aubert.General CentralBlocks

universe u l g d

/-- To evaluate a fixed split central cocharacter, only its nonzero
coordinates need the scalar identities on the associated signed blocks. -/
def ClassicalSupportedCenterStatement : Prop :=
  ∀ {k : Kind} {n : ℕ} (L : Levi k n)
    {B : Type u} [Field B] {K : Type l} [Field K] [Algebra B K]
    {G : Type g} [Group G] [TopologicalSpace G] {U : Frame k n K G} {D : Parabolic G}
    (h : U.Realizes L D B) (t : Bˣ) (τ : Lattice n →+ Additive ℂˣ)
    {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V)
    (y : L.splitCenter),
    (∀ i : Fin n, y.val i ≠ 0 → ∃ m : D.M,
      U.read (m : G) = torus k K (block L i) (Units.map (algebraMap B K).toMonoidHom t) ∧
      ∀ v, π m v = ((τ (block L i)).toMul : ℂ) • v) →
    ∀ v, π (Frame.eval h y t) v = ((τ y.val).toMul : ℂ) • v

end Langlands.Endoscopy.GenericIntertwining
