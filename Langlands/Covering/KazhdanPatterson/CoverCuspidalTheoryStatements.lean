import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Group.LeftQuotient
import Langlands.Representation.Jacquet.LocalizationExactnessStatement
import Langlands.Representation.Category.Subquotients

/-! # Parabolic geometry and the basic cuspidal theory of covered standard Levis of `GL_r` -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u

/-- The parabolic geometry of covered standard Levis `M̃_K` of a cover of `GL_r`, for
`I ⊆ K`: the quotient `(P̃_I ∩ M̃_K) \ M̃_K` is compact; the lifted radical `Ũ_I ∩ M̃_K` is a
limit of compact subgroups; the Levi projection `P̃_I ∩ M̃_K → M̃_I` of the decomposition
`P̃_I ∩ M̃_K = M̃_I ⋉ (Ũ_I ∩ M̃_K)` is continuous. Moreover, if a lift `g` of a permutation
matrix conjugates `M̃_I` onto `M̃_J`, then `I` and `J` have the same number of roots. -/
def KPLeviParabolicGeometryStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
    letI : TopologicalSpace σ.Extension := D.topology
    (∀ I K : Finset (Fin (r - 1)), I ⊆ K →
      CompactSpace (Induction.LeftQuotient
        ((kpStandardParabolic σ I).subgroupOf (kpStandardLevi σ K)))) ∧
    (∀ I K : Finset (Fin (r - 1)), I ⊆ K →
      Jacquet.Localization.IsLimitOfCompactSubgroups
        ((kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ K))) ∧
    (∀ (I K : Finset (Fin (r - 1))) (hIK : I ⊆ K),
      Continuous (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK).projection) ∧
    ∀ (I J : Finset (Fin (r - 1))) (g : σ.Extension), KPWeylAssociate σ I J g →
      (∀ x : σ.Extension, x ∈ kpStandardLevi σ J ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) →
      J.card = I.card

/-- Normalized Jacquet restriction and normalized induction between covered standard Levis of
a cover of `GL_r` are transitive: for `I ⊆ J ⊆ K`, `r^J_I ∘ r^K_J ≅ r^K_I` and
`i^K_J ∘ i^J_I ≅ i^K_I` as functors. -/
def KPLeviParabolicStagesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
    letI : TopologicalSpace σ.Extension := D.topology
    (∀ (I J K : Finset (Fin (r - 1))) (hIJ : I ⊆ J) (hJK : J ⊆ K),
      Nonempty (kpLeviJacquet.{u, u} σ D hn hJK ⋙ kpLeviJacquet.{u, u} σ D hn hIJ ≅
        kpLeviJacquet.{u, u} σ D hn (hIJ.trans hJK))) ∧
    ∀ (I J K : Finset (Fin (r - 1))) (hIJ : I ⊆ J) (hJK : J ⊆ K),
      Nonempty (kpLeviInduction.{u, u} σ D hn hIJ ⋙ kpLeviInduction.{u, u} σ D hn hJK ≅
        kpLeviInduction.{u, u} σ D hn (hIJ.trans hJK))

/-- The basic cuspidal theory of Bernstein–Zelevinsky (2.5, 2.8, 2.9) inside a covered standard
Levi `M̃_K` of a cover of `GL_r`. Here a cuspidal datum is an irreducible representation `ρ` of
a covered standard Levi `M̃_I`, `I ⊆ K`, whose proper normalized Jacquet modules vanish.
1. Every irreducible smooth representation of `M̃_K` is a subrepresentation of `i^K_I ρ` for
   some cuspidal datum `(I, ρ)`.
2. `i^K_I ρ` has finite length for every cuspidal datum `(I, ρ)`.
3. If an irreducible representation of `M̃_K` is a subquotient of both `i^K_I ρ` and
   `i^K_{I'} ρ'` for cuspidal data `(I, ρ)` and `(I', ρ')`, then some lift `g ∈ M̃_K` of a
   permutation matrix conjugates `M̃_I` onto `M̃_{I'}` with `ρ' ≅ ᵍρ`.
4. If `(I, ρ)` is a cuspidal datum, `g ∈ M̃_K` lifts a permutation matrix and conjugates `M̃_I`
   onto `M̃_{I'}`, and `ρ' ≅ ᵍρ`, there is a nonzero intertwiner `i^K_I ρ → i^K_{I'} ρ'`. -/
def KPLeviCuspidalTheoryStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ K : Finset (Fin (r - 1)),
    (∀ τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K), τ.IsIrreducible →
      ∃ (I : Finset (Fin (r - 1))) (hIK : I ⊆ K)
        (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
        ρ.IsIrreducible ∧ IsKPStandardCuspidal σ D hn I ρ ∧
        SmoothRep.IsSubrepresentation τ ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)) ∧
    (∀ (I : Finset (Fin (r - 1))) (hIK : I ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ).HasFiniteLength) ∧
    (∀ (I I' : Finset (Fin (r - 1))) (hIK : I ⊆ K) (hI'K : I' ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I'))
      (τ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ρ'.IsIrreducible → IsKPStandardCuspidal σ D hn I' ρ' →
      τ.IsIrreducible →
      SmoothRep.IsSubquotient τ ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ) →
      SmoothRep.IsSubquotient τ ((kpLeviInduction.{u, u} σ D hn hI'K).obj ρ') →
      ∃ g ∈ kpStandardLevi σ K, KPWeylAssociate σ I I' g ∧
        ∃ hg : ∀ x : σ.Extension,
            x ∈ kpStandardLevi σ I' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I,
          Nonempty (ρ' ≅ (conjugationFunctor g hg).obj ρ)) ∧
    ∀ (I I' : Finset (Fin (r - 1))) (hIK : I ⊆ K) (hI'K : I' ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ∀ g ∈ kpStandardLevi σ K, KPWeylAssociate σ I I' g →
      ∀ hg : (∀ x : σ.Extension,
          x ∈ kpStandardLevi σ I' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I),
        Nonempty (ρ' ≅ (conjugationFunctor g hg).obj ρ) →
        ∃ (f : (kpLeviInduction.{u, u} σ D hn hIK).obj ρ ⟶
            (kpLeviInduction.{u, u} σ D hn hI'K).obj ρ')
          (x : (kpLeviInduction.{u, u} σ D hn hIK).obj ρ), SmoothRep.hom f x ≠ 0

end Langlands.KazhdanPatterson
