import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Representation.Filtration.ObjectDefinitions

/-! # Associated cuspidal data of covered standard Levis of `GL_r` give the same Jordan–Hölder factors -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u

/-- Bernstein–Zelevinsky 2.9 (i) ⇒ (iii) inside a covered standard Levi `M̃_K` of a cover of
`GL_r`: if `(I, ρ)` is a cuspidal datum in `M̃_K` (an irreducible representation `ρ` of `M̃_I`,
`I ⊆ K`, whose proper normalized Jacquet modules vanish), and a lift `g ∈ M̃_K` of a permutation
matrix conjugates `M̃_I` onto `M̃_{I'}` with `ρ' ≅ ᵍρ`, then `i^K_I ρ` and `i^K_{I'} ρ'` have the
same Jordan–Hölder factors, with multiplicities. -/
def KPLeviCuspidalJordanHolderStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (K I I' : Finset (Fin (r - 1))) (hIK : I ⊆ K) (hI'K : I' ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
      (ρ' : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I')),
      ρ.IsIrreducible → IsKPStandardCuspidal σ D hn I ρ →
      ∀ g ∈ kpStandardLevi σ K, KPWeylAssociate σ I I' g →
      ∀ hg : (∀ x : σ.Extension,
          x ∈ kpStandardLevi σ I' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I),
        Nonempty (ρ' ≅ (conjugationFunctor g hg).obj ρ) →
        HaveSameJordanHolderFactors
          (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ))
          (SmoothRep.toRep.obj ((kpLeviInduction.{u, u} σ D hn hI'K).obj ρ'))

end Langlands.KazhdanPatterson
