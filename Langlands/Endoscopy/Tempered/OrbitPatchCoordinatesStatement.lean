import Langlands.Endoscopy.Tempered.OrbitCellStatement

/-! # Pullback of normalized Whittaker cells under equivariant coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe f y z g h

/-- Pull back the full patch, including quotient measures, along equivariant
coordinates preserving the pairings and identifying the two lattices. -/
def OrbitPatchCoordinatesStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [MulAction G Y]
    {Z : Type z} [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [TopologicalSpace Z]
    [IsModuleTopology F Z] [MulAction H Z]
    {β : LinearMap.BilinForm F Y} {γ : LinearMap.BilinForm F Z}
    (hs : β.IsSymm) (hn : β.Nondegenerate) (hs' : γ.IsSymm) (hn' : γ.Nondegenerate)
    (b : G ≃ₜ* H) (L : Y ≃L[F] Z) (M : AddSubgroup Y) (N : AddSubgroup Z) (x : Y)
    (D : Distribution Y) (R : Distribution Z) (d : ℕ) (t : ℕ → Fˣ),
    let P := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator (M : Set Y)
    let Q := (isSelfDualBicharacter_pairingCharacter ψ hs' hn').annihilator (N : Set Z)
    (∀ g : G, ∀ y, L (g • y) = b g • L y) → (∀ y w, β y w = γ (L y) (L w)) →
    (∀ y, L y ∈ N ↔ y ∈ M) → (∀ φ, R φ = D (Hecke.TestFunction.pullback L.toHomeomorph φ)) →
    OrbitPatch H (L x) R d (fun n => dilationRadius (t n))
      (fun n => {z | z - L x ∈ scaledSubgroup Q (t n)}) →
    OrbitPatch G x D d (fun n => dilationRadius (t n))
      (fun n => {y | y - x ∈ scaledSubgroup P (t n)})

end Langlands.Endoscopy.Tempered
