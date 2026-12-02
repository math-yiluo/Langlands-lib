import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.Filtration.ActualGradedExtraction

/-! # The geometric lemma and the cuspidal splitting inside covered standard Levis of `GL_r` -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u

/-- The geometric lemma of Bernstein–Zelevinsky (2.12) for a cuspidal representation `ρ` of a
covered standard Levi `M̃_I` of a cover of `GL_r`, read inside a larger covered standard Levi
`M̃_K` (`I, J ⊆ K`). The normalized Jacquet module `r^K_J (i^K_I ρ)` has a finite filtration
whose grades are of three kinds. A grade indexed by `full` is isomorphic to the conjugate
`ᵍρ` of `ρ` by a lift `g ∈ M̃_K` of a permutation matrix with `M̃_J = g M̃_I g⁻¹`, and these
grades correspond bijectively to the classes modulo `M̃_I` of such lifts `g ∈ M̃_K`. Every
other grade is zero or isomorphic to `i^J_{J'} (ᵍρ)` for some proper subset `J' ⊂ J` with
`|J'| = |I|` and a lift `g ∈ M̃_K` of a permutation matrix with `M̃_{J'} = g M̃_I g⁻¹`. -/
def KPLeviCuspidalGeometricLemmaStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (I J K : Finset (Fin (r - 1))) (hIK : I ⊆ K) (hJK : J ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
      IsKPStandardCuspidal σ D hn I ρ →
      ∃ (m : ℕ) (s : ObjectRepFiltration
          ((kpLeviJacquet.{u, u} σ D hn hJK).obj
            ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)).obj m)
        (full : Finset (Fin m)) (g : Fin m → σ.Extension),
        (∀ j ∈ full, g j ∈ kpStandardLevi σ K ∧ KPWeylAssociate σ I J (g j) ∧
          ∃ hg : ∀ x : σ.Extension,
              x ∈ kpStandardLevi σ J ↔ (g j)⁻¹ * x * g j ∈ kpStandardLevi σ I,
            Nonempty (s.smoothGradedObject j ≅ (conjugationFunctor (g j) hg).obj ρ)) ∧
        (∀ j, j ∉ full →
          Subsingleton (s.smoothGradedObject j) ∨
          ∃ (J' : Finset (Fin (r - 1))) (hJ' : J' ⊂ J),
            J'.card = I.card ∧ g j ∈ kpStandardLevi σ K ∧ KPWeylAssociate σ I J' (g j) ∧
            ∃ hg : ∀ x : σ.Extension,
                x ∈ kpStandardLevi σ J' ↔ (g j)⁻¹ * x * g j ∈ kpStandardLevi σ I,
              Nonempty (s.smoothGradedObject j ≅
                (kpLeviInduction.{u, u} σ D hn hJ'.subset).obj
                  ((conjugationFunctor (g j) hg).obj ρ))) ∧
        (∀ j ∈ full, ∀ j' ∈ full, (g j)⁻¹ * g j' ∈ kpStandardLevi σ I → j = j') ∧
        (∀ h ∈ kpStandardLevi σ K, KPWeylAssociate σ I J h →
          (∀ x : σ.Extension, x ∈ kpStandardLevi σ J ↔ h⁻¹ * x * h ∈ kpStandardLevi σ I) →
          ∃ j ∈ full, (g j)⁻¹ * h ∈ kpStandardLevi σ I)

/-- Bernstein–Zelevinsky 2.4 for covered standard Levis `M̃_K` of a cover of `GL_r`, for all
smooth representations. First, an irreducible cuspidal representation of `M̃_K` is not a
subquotient of a representation `i^K_{J'} θ` induced from a proper covered standard Levi
`M̃_{J'}` (2.4 (a), (d)). Second, an irreducible cuspidal subquotient of a representation of
finite length of `M̃_K` is a quotient of it (2.4 (b)). -/
def KPLeviCuspidalSplittingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
    letI : TopologicalSpace σ.Extension := D.topology
    (∀ (K J' : Finset (Fin (r - 1))) (hJ'K : J' ⊂ K)
      (θ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J'))
      (τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)),
      τ.IsIrreducible → IsKPStandardCuspidal σ D hn K τ →
      ¬ SmoothRep.IsSubquotient τ ((kpLeviInduction.{u, u} σ D hn hJ'K.subset).obj θ)) ∧
    ∀ (K : Finset (Fin (r - 1))) (X ω : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)),
      X.HasFiniteLength → ω.IsIrreducible → IsKPStandardCuspidal σ D hn K ω →
      SmoothRep.IsSubquotient ω X →
      ∃ f : X ⟶ ω, Function.Surjective (SmoothRep.hom f)

end Langlands.KazhdanPatterson
