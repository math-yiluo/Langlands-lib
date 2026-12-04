import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Covering.KazhdanPatterson.KPLeviDoubleCosets
import Langlands.Representation.Filtration.ActualGradedExtraction

/-! # The geometric lemma inside covered standard Levis of `GL_r` -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (permutation)
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (conjugationFunctor)

attribute [local instance] trivialCoefficientAction

universe u

/-- The geometric lemma of Bernstein–Zelevinsky (Theorem 5.2, Geometrical Lemma 2.12) for a
cover of `GL_r`, in the form of Kaplan–Lapid–Zou, Proposition 5.7, read inside a covered
standard Levi `M̃_K`: for `I, J ⊆ K` and an arbitrary smooth representation `ρ` of `M̃_I`, the
normalized Jacquet module `r^K_J (i^K_I ρ)` has a finite filtration whose graded pieces are
indexed bijectively by the minimal representatives `w` of `W_J \ W_K / W_I`. The piece indexed
by `w` is isomorphic to `i^J_{J_w} (ᵍ (r^I_{I_w} ρ))`. Here `g ∈ M̃_K` lifts the permutation
matrix of `w`, `M̃_{I_w} = M̃_I ∩ g⁻¹ M̃_J g` is the covered standard Levi of
`M_I ∩ w⁻¹ M_J w`, and `M̃_{J_w} = g M̃_{I_w} g⁻¹` is the covered standard Levi of
`w M_I w⁻¹ ∩ M_J`. -/
def KPLeviGeometricLemmaStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (I J K : Finset (Fin (r - 1))) (hIK : I ⊆ K) (hJK : J ⊆ K)
      (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)),
      ∃ (m : ℕ) (s : ObjectRepFiltration
          ((kpLeviJacquet.{u, u} σ D hn hJK).obj
            ((kpLeviInduction.{u, u} σ D hn hIK).obj ρ)).obj m)
        (e : Fin m ≃ KPLeviMinimalReps I J K),
        ∀ j : Fin m, ∃ (Iw Jw : Finset (Fin (r - 1))) (hIw : Iw ⊆ I) (hJw : Jw ⊆ J)
          (g : σ.Extension),
          g ∈ kpStandardLevi σ K ∧ projection σ g = permutation r F (e j).val ∧
          (∀ x : σ.Extension, x ∈ kpStandardLevi σ Iw ↔
            x ∈ kpStandardLevi σ I ∧ g * x * g⁻¹ ∈ kpStandardLevi σ J) ∧
          ∃ hg : ∀ x : σ.Extension,
              x ∈ kpStandardLevi σ Jw ↔ g⁻¹ * x * g ∈ kpStandardLevi σ Iw,
            Nonempty (s.smoothGradedObject j ≅
              (kpLeviInduction.{u, u} σ D hn hJw).obj
                ((conjugationFunctor g hg).obj ((kpLeviJacquet.{u, u} σ D hn hIw).obj ρ)))

end Langlands.KazhdanPatterson
