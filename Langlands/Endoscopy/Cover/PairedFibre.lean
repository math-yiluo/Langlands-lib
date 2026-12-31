import Langlands.Endoscopy.Cover.PairedPrime
import Langlands.Endoscopy.Cover.CoverSquare

/-! # The prime factor on a pair of group fibres -/

noncomputable section
namespace Langlands.Endoscopy.Cover
open GroupTheory
open scoped Classical

universe u v w z r s

section
variable {S : Type u} [Group S] {D E : Type w} [Group D] [Group E] {n : ℕ}
  (H : GroupExtension (rootsOfUnity n ℂ) D S) (G : GroupExtension (rootsOfUnity n ℂ) E S)
  {Y Z : Type r} [Group Y] [Group Z] (i : D →* Y) (j : E →* Z) (t : S)

/-- Both group elements come from this torus lift of the fixed point. -/
def IsPairLift (y : Y) (z : Z) (p : Pullback H.rightHom G.rightHom) : Prop :=
  H.rightHom p.val.1 = t ∧ i p.val.1 = y ∧ j p.val.2 = z

/-- Extension of a function on torus pairs by zero off the specified pair of fibres. -/
def pairedFibre (f : Pullback H.rightHom G.rightHom → ℂ) (y : Y) (z : Z) : ℂ :=
  if h : ∃ p, IsPairLift H G i j t y z p then f h.choose else 0
end

/-- Cartesian restrictions give the two-variable factor at group level over
a fixed related pair. Using the same torus coordinates compares the values
for other embeddings and for a new pinning function. -/
def PairedFibreStatement : Prop :=
  ∀ {S : Type u} [Group S] [TopologicalSpace S] {V : Type v} [Group V]
    {D E : Type w} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]
    {A : Type z} [Group A] {Y Z : Type r} [Group Y] [Group Z] [TopologicalSpace Y] [TopologicalSpace Z]
    {M N : Type s} [Group M] [Group N] {n : ℕ}
    (R : GroupExtension (rootsOfUnity 2 ℂ) V S)
    (H : GroupExtension (rootsOfUnity n ℂ) D S) (G : GroupExtension (rootsOfUnity n ℂ) E S)
    (X : GroupExtension (rootsOfUnity n ℂ) A S)
    (C : GroupExtension (rootsOfUnity n ℂ) Y M) (J : GroupExtension (rootsOfUnity n ℂ) Z N)
    (π : Pullback H.rightHom G.rightHom →* A) (pin : V → ℂ)
    (I : Pullback R.rightHom X.rightHom →* ℂˣ), IsPairedPrime R H G X π pin I →
    ∀ (d : S →* M) (e : S →* N) (i : D →* Y) (j : E →* Z),
    CartesianCover C H d i → CartesianCover J G e j → ∀ (t : S) (ε : ℂ),
      let F := pairedPrime R H G X π pin I ε
      let Δ := pairedFibre H G i j t F
      (∀ y z, (∃! p, IsPairLift H G i j t y z p) ↔ C.rightHom y = d t ∧ J.rightHom z = e t) ∧
      (∀ y z, C.rightHom y ≠ d t ∨ J.rightHom z ≠ e t → Δ y z = 0) ∧
      (∀ z, (fun y => Δ y z) ∈ antiGenuineSpace C (rootsOfUnity n ℂ).subtype) ∧
      (∀ y, Δ y ∈ genuineSpace J (rootsOfUnity n ℂ).subtype) ∧
      ∀ p : Pullback H.rightHom G.rightHom, H.rightHom p.val.1 = t →
        Δ (i p.val.1) (j p.val.2) = F p ∧
        ∀ (d' : S →* M) (e' : S →* N) (i' : D →* Y) (j' : E →* Z),
          CartesianCover C H d' i' → CartesianCover J G e' j' →
          pairedFibre H G i' j' t F (i' p.val.1) (j' p.val.2) = Δ (i p.val.1) (j p.val.2) ∧
          ∀ r, R.rightHom r = t → pin r ≠ 0 → ∀ pin' ∈ genuineSpace R (rootsOfUnity 2 ℂ).subtype,
            pairedFibre H G i' j' t (pairedPrime R H G X π pin' I ε) (i' p.val.1) (j' p.val.2) =
              pin r * (pin' r)⁻¹ * Δ (i p.val.1) (j p.val.2)

end Langlands.Endoscopy.Cover
