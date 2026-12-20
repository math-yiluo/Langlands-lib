import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Classification.Supercuspidal
import Langlands.Representation.Plancherel.NormalizedProductInduction
import Langlands.Representation.Category.Subquotients

/-! # A supercuspidal general linear factor of `i_P ∘ r_P` on a product group

Let `M ≅ GL_n(E) × H` and let `P = L ⋉ U` be a parabolic of `M` which is a product of a
conjugate of a standard block parabolic of `GL_n(E)` and a subgroup of `H`. If an irreducible
external tensor `ρ ⊠ σ` with `ρ` supercuspidal is a subquotient of `i_P r_P Y` for an
irreducible admissible `Y`, then `Y` itself is `ρ ⊠ σ'` for some `σ'`.
-/

noncomputable section

namespace Langlands.Aubert.General

open CategoryTheory

universe u v

/-- The pullback along `c : M ≃ₜ* GL_n(E) × H` of the smooth external tensor `ρ ⊠ σ`. -/
abbrev productPullbackExternal {E : Type u} [Field E] [TopologicalSpace E]
    {M : Type u} [Group M] [TopologicalSpace M] {H : Type u} [Group H] [TopologicalSpace H]
    {n : ℕ} (c : M ≃ₜ* (GeneralLinear n E × H))
    (ρ : SmoothRep.{0, u, v} ℂ (GeneralLinear n E)) (σ : SmoothRep.{0, u, v} ℂ H) :
    SmoothRep.{0, u, v} ℂ M :=
  SmoothRep.pullback c (Plancherel.binaryExternalObject ρ σ)

/-- Supercuspidal general linear factors of the terms `i_P ∘ r_P` of a product group.

Let `E` be a nonarchimedean local field, `M` a locally compact, Hausdorff, second-countable
nonarchimedean group with a topological isomorphism `c : M ≃ₜ* GL_n(E) × H`, and
`P = L ⋉ U` a decomposition in `M` with `U` closed and `P \ M` compact. Suppose that `c`
carries `P`, `L`, `U` onto `Q_A × Q`, `L_A × N`, `U_A × V`, where `Q_A`, `L_A`, `U_A` are the
conjugates by one `g ∈ GL_n(E)` of the standard upper block parabolic, its block diagonal
Levi and its unipotent radical for one block shape `B` (the one-block shape gives
`Q_A = GL_n(E)`). Let `Y` be an irreducible admissible smooth representation of `M`, `ρ`
an irreducible supercuspidal representation of `GL_n(E)` and `σ` a smooth representation
of `H` such that `(ρ ⊠ σ) ∘ c` is irreducible (so `σ ≠ 0`; the zero representation is a
subquotient of everything). If `(ρ ⊠ σ) ∘ c` is a subquotient of the normalized induction
of the normalized Jacquet module `i_P (r_P Y)`, then `Y ≅ (ρ ⊠ σ') ∘ c` for some smooth representation `σ'`
of `H`. -/
def SupercuspidalFactorInductionJacquetStatement : Prop :=
  ∀ (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    (M : Type u) [Group M] [TopologicalSpace M] [NonarchimedeanGroup M]
    [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]
    (H : Type u) [Group H] [TopologicalSpace H]
    (n : ℕ) (c : M ≃ₜ* (GeneralLinear n E × H))
    (P L U : Subgroup M) (h : IsSemidirectDecomposition P L U) (hU : IsClosed (U : Set M)),
    CompactSpace (Induction.LeftQuotient P) →
    ∀ (B : GeneralLinear.BlockShape n) (g : GeneralLinear n E) (Q N V : Subgroup H),
      P.map c.toMonoidHom = ((B.parabolic E).map (MulAut.conj g).toMonoidHom).prod Q →
      L.map c.toMonoidHom = ((B.leviSubgroup E).map (MulAut.conj g).toMonoidHom).prod N →
      U.map c.toMonoidHom = (B.conjugateUnipotent g).prod V →
      ∀ (Y : SmoothRep.{0, u, max u v} ℂ M), Y.IsIrreducible → Y.IsAdmissible →
      ∀ (ρ : SmoothRep.{0, u, max u v} ℂ (GeneralLinear n E))
        (σ : SmoothRep.{0, u, max u v} ℂ H),
        ρ.IsIrreducible → GeneralLinear.IsSupercuspidal ρ.representation →
        (productPullbackExternal c ρ σ).IsIrreducible →
        SmoothRep.IsSubquotient (productPullbackExternal c ρ σ)
          ((inductionJacquetFunctor.{u, v} h hU).obj Y) →
        ∃ σ' : SmoothRep.{0, u, max u v} ℂ H,
          Nonempty (Y ≅ productPullbackExternal c ρ σ')

end Langlands.Aubert.General
