import Langlands.Endoscopy.Tempered.OrbitCellStatement

/-! # Compact open subgroups adapted to the alternating orbit form -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe f y

/-- The two complementary projections are adjoint for the skew pairing
`(m,y) ↦ β (d m) y`. Find a compact open subgroup stable under projection and
self-dual modulo the kernel, including the rescaled inverse character test. -/
def AdaptedLatticeStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (d : Y →ₗ[F] Y) (q : Y →L[F] Y),
    (∀ m, q (q m) = q m) → (∀ m y, β (d m) y = -β (d y) m) →
    (∀ m y, β (d (q m)) y = β (d m) (y - q y)) →
    let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
    let Z := (LinearMap.ker d).toAddSubgroup
    ∃ L : AddSubgroup Y, IsOpen (L : Set Y) ∧ IsCompact (L : Set Y) ∧
      ∀ t : Fˣ, let N := scaledSubgroup L t
      (∀ m ∈ N, q m ∈ N) ∧
      (∀ m, d m ∈ scaledSubgroup (hB.annihilator (L : Set Y)) t ↔ m ∈ N ⊔ Z) ∧
      ∀ (x : Y) (b : Y →+ Y →+ Y), (∀ m y, β (d m) y = β x (b m y)) →
        ∀ m, (∀ y ∈ N, Circle.toUnits (ψ (β (-((t ^ 2)⁻¹ • x)) (b m y))) = 1) ↔ m ∈ N ⊔ Z

end Langlands.Endoscopy.Tempered
