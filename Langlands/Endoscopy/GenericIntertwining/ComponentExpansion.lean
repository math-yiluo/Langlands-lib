import Langlands.Endoscopy.GenericIntertwining.ComponentZeroExtension
import Langlands.Endoscopy.GenericIntertwining.ParabolicTransport
import Langlands.Endoscopy.GenericIntertwining.ChangeCompactPicture

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

universe u w l

/-- Apply an operator on the open subgroup, identified with `L` via `e`, to the
restriction of every right translate. The same translate of the output must restrict
to the result. -/
def Component.OnCosets {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {H : Subgroup G} {L : Type u} [Group L] [TopologicalSpace L]
    [LocallyCompactSpace L] [NonarchimedeanGroup L] (e : H ≃ₜ* L)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    {M : Subgroup G} {N : Subgroup L} {P Q : LeviParabolic M} {R S : LeviParabolic N}
    {π : Representation ℂ M V} {σ : Representation ℂ N V}
    (A : (R.toParabolic.ind σ).IntertwiningMap (S.toParabolic.ind σ))
    (B : (P.toParabolic.ind π).IntertwiningMap (Q.toParabolic.ind π)) : Prop :=
  ∀ (f : P.toParabolic.sections π) (g : G), ∃ u : R.toParabolic.sections σ,
    (∀ x : H, R.toParabolic.eval σ u (e x) = P.toParabolic.eval π f (x.val * g)) ∧
    (∀ x : H, S.toParabolic.eval σ (A u) (e x) = Q.toParabolic.eval π (B f) (x.val * g))

open Component in
/-- Extend a family of intertwiners to the two cosets of an open subgroup. All
finite analytic expansions on flat inputs pass to the extension, including those
with a scalar denominator and those valid only near a single parameter. -/
def ComponentExpansionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {H : Subgroup G} [LocallyCompactSpace H]
    {L : Type u} [Group L] [TopologicalSpace L] [LocallyCompactSpace L] [NonarchimedeanGroup L]
    (e : H ≃ₜ* L) (K : Subgroup G) (K' : Subgroup L) (k : G),
    IsOpen (H : Set G) → k ∈ K → k ∉ H → (∀ g : G, g ∉ H → g * k⁻¹ ∈ H) →
    (∀ x : H, e x ∈ K' ↔ x.val ∈ K) →
  ∀ {M : Subgroup G} {N : Subgroup L} (P Q : LeviParabolic M) (R S : LeviParabolic N)
    (hP : P.P ≤ H) (hQ : Q.P ≤ H)
    (a : (part (radical_le (D := P.toParabolic) hP)).Transport e R.toParabolic)
    (b : (part (radical_le (D := Q.toParabolic) hQ)).Transport e S.toParabolic)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    {Λ : Type l} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    (π : Λ → Representation ℂ M V) (σ : Λ → Representation ℂ N V),
    (∀ z, leviPart (radical_le (D := P.toParabolic) hP) (π z) =
      (σ z).comp a.leviEquiv.toMonoidHom) →
    (∀ z, leviPart (radical_le (D := Q.toParabolic) hQ) (π z) =
      (σ z).comp b.leviEquiv.toMonoidHom) →
  ∀ A : ∀ z, (R.toParabolic.ind (σ z)).IntertwiningMap (S.toParabolic.ind (σ z)),
  ∃ B : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z)),
    (∀ z, OnCosets (P := P) (Q := Q) (R := R) (S := S) (π := π z) (σ := σ z) e (A z) (B z)) ∧
    ∀ (d : Λ → ℂ) (U : Set Λ) (l : Filter Λ),
      (∀ f : ∀ z, R.toParabolic.sections (σ z), R.Flat K' σ f →
        S.ExpandsAlong K' σ U l (fun z => d z • A z (f z))) →
      ∀ f : ∀ z, P.toParabolic.sections (π z), P.Flat K π f →
        Q.ExpandsAlong K π U l (fun z => d z • B z (f z))

end Langlands.Endoscopy.GenericIntertwining
