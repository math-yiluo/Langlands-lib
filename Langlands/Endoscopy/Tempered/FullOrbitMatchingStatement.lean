import Langlands.Endoscopy.Tempered.FullOrbitSumStatement
import Langlands.Endoscopy.Tempered.LeviTargetRestrictionStatement
import Langlands.Endoscopy.Tempered.CosetRestrictionStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis
open scoped Classical

universe b m a d g k r j l z y v w x h

/-- Supply the geometric hypotheses of the full Levi comparison from two
rational decompositions and the integer relation between their degrees. -/
def FullOrbitMatchingStatement : Prop :=
  ∀ {ι : Type b} [Fintype ι] [DecidableEq ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {Z : ι → Type z} [∀ i, Group (Z i)] [∀ i, TopologicalSpace (Z i)]
    [∀ i, IsTopologicalGroup (Z i)] [∀ i, SecondCountableTopology (Z i)]
    [∀ i, T2Space (Z i)] [∀ i, LocallyCompactSpace (Z i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    {Γ : ι → Type a} {μ : ∀ i, Measure (H i)} {σ : ∀ i, H i →* H i} {κ : ∀ i, Measure (Z i)}
    (O : LeviOrbitFamily.{b,m,d,a} Γ μ σ)
    (E : LeviOrbitFamily.{b,z,l,a} Γ κ (fun i => MonoidHom.id (Z i)))
    {M : Type g} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {ν : Measure M} [ν.IsHaarMeasure] {θ : M →* M}
    {L : Type h} [Group L] [TopologicalSpace L] (N : Subgroup M) (hN : IsOpen (N : Set M))
    (α : L ≃ₜ* (∀ i, H i)) (β : L ≃ₜ* N)
    {Y : ι → Type y} [∀ i, Group (Y i)] [∀ i, TopologicalSpace (Y i)]
    [∀ i, IsTopologicalGroup (Y i)] [∀ i, T2Space (Y i)] [∀ i, LocallyCompactSpace (Y i)]
    [MeasurableSpace (∀ i, Y i)] [BorelSpace (∀ i, Y i)]
    {η : Measure (∀ i, Y i)} [η.IsHaarMeasure]
    (U : ∀ i, Set (Y i)) (hU : ∀ i, IsOpen (U i)) (ζ : ∀ i, Z i ≃ₜ U i)
    (e : (∀ i, Z i) →* (∀ i, Y i)), (∀ z i, e z i = (ζ i (z i)).val) →
    ∀ (idx : ℕ) (t : ι → ℕ), 0 < idx → (∀ i, 0 < t i) →
    ∀ {Ξ : Type x} (S : Ξ → FullOrbitForm.{g,r} ν θ)
      (T : Ξ → FullOrbitForm.{max b y,v} η (MonoidHom.id (∀ i, Y i)))
      {K : Ξ → Type k} [∀ ξ, Fintype (K ξ)] (γ : ∀ ξ, K ξ → ∀ i, Γ i) (w : ∀ ξ, K ξ → ℂ)
      (p q : Ξ → ℕ), (∀ ξ, 0 < p ξ) → (∀ ξ, 0 < q ξ) →
      (∀ ξ, q ξ * (∏ i, t i) = p ξ * idx) →
      (∀ ξ, RationalProductCover.{b,m,a,d,g,k,r,j} O (S ξ)
        (N.subtype.comp (β.toMonoidHom.comp α.symm.toMonoidHom)) (γ ξ) (w ξ) (p ξ)) →
      (∀ ξ, RationalProductCover.{b,z,a,l,max b y,k,v,w} E (T ξ) e (γ ξ) (w ξ) (q ξ)) →
    let pull := Hecke.TestFunction.pullback α.toHomeomorph
    let src := fun f => cosetTest N hN 1 (Hecke.TestFunction.pullback β.symm.toHomeomorph (pull f))
    let tgt := productExtension U hU ζ
    let u := (idx : ℂ) / ↑(∏ i, t i)
    ∃ (A₀ : Ξ → Distribution M) (D₀ : Ξ → Distribution (∀ i, Y i))
      (Λ : Ξ → ((∀ i, Γ i) → ℂ) →ₗ[ℂ] ℂ),
      (∀ ξ f, A₀ ξ f = (S ξ).value f) ∧ (∀ ξ g, D₀ ξ g = (T ξ).value g) ∧
      (∀ ξ (f g : SchwartzBruhat M), (∀ n : N, f (n : M) = g (n : M)) → A₀ ξ f = A₀ ξ g) ∧
      (∀ ξ f, A₀ ξ (src f) = u * Λ ξ (fun y => O.productSum y f)) ∧
      (∀ ξ g, D₀ ξ (tgt g) = Λ ξ (fun y => E.productSum y g)) ∧
      u * ↑(∏ i, t i) = (idx : ℂ) ∧
      ∀ f g, (∀ y, O.productSum y f = E.productSum y g) →
        ∀ ξ, (S ξ).value (src f) = (T ξ).value (u • tgt g)

end Langlands.Endoscopy.Tempered
