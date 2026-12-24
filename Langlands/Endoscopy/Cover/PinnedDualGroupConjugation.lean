import Langlands.Endoscopy.Cover.PinnedDualGroup

/-! # Conjugations of a pinned dual group that preserve its splitting (statement)

For a pinned complex dual group `D : PinnedDualGroup P b L` realized in a matrix L-group, this
file states `PinnedDualGroup.PinnedConjugationStatement`. Suppose `(g, w) ∈ L.group`, conjugation
by `g` acts on the torus `j(T̂)` as the Galois action of `w` followed by a Weyl element, and it
permutes the simple root homomorphisms. Then conjugation by `g` is the matrix form of an
automorphism `θ` of the pinned group, and `θ` acts on `X^*(T̂) ≅ Y` as in the field `pinned` of
`IsPinnedWeilSection`.

The file states and proves nothing else.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

/-- Conjugation by the `GL_n`-component `g` of an element `(g, w)` of `L.group` that preserves the
splitting of a pinned dual group `D` is a pinned algebraic automorphism. The hypotheses:

* for some Weyl element `ω`, `g j(t) g⁻¹ = j(ω⁻¹ · (t ∘ ρ(q w)⁻¹))` for all `t ∈ T̂ = Hom(Y, ℂ^×)`,
  where `ρ(q w)` is the Galois action of `q w` on `Y` (`torusAction`) and `ω⁻¹` acts on `T̂`
  through its coweight map (`weylOnDual`);
* for each simple coroot `i` of `b` there is a simple coroot `i'` of `b` with
  `g x_i(c) g⁻¹ = x_{i'}(c)` for all `c`.

The conclusion: some automorphism `θ` of the pinned group `D.group` satisfies
`D.matrix (θ x) = g D.matrix(x) g⁻¹` on complex points, and for some Weyl element `ω` its action on
characters satisfies `datum (χ ∘ θ_T) = ρ(q w)⁻¹ (ω⁻¹ (datum χ))`. This is the field `pinned` of
`IsPinnedWeilSection` at `w` for `s w = g`. -/
def PinnedDualGroup.PinnedConjugationStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (I : Type v) (P : SplitPairing F K T I)
    (b : P.Base) (W : Type w) [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
    (L : MatrixLGroup W) (D : PinnedDualGroup P b L) (w : W) (g : ComplexGL L.n),
    (g, w) ∈ L.group →
    (∃ ω : P.weylGroup, ∀ t, g * D.torusEmbedding t * g⁻¹ =
      D.torusEmbedding (weylOnDual P ω⁻¹
        (t.comp (torusAction F K T (q w)⁻¹).toAddMonoidHom.toMultiplicative))) →
    (∀ i ∈ b.support, ∃ i' ∈ b.support, ∀ c,
      g * D.rootEmbedding i c * g⁻¹ = D.rootEmbedding i' c) →
    ∃ θ : D.pinning.Iso D.pinning,
      (∀ x, D.matrix (rationalPoints.map θ.groupIso.hom x) = g * D.matrix x * g⁻¹) ∧
      ∃ ω : P.weylGroup, ∀ χ : characterLattice D.pinning.torus,
        D.datum.weightMap ((characterLattice.congr θ.torusIso).symm χ) =
          torusAction F K T (q w)⁻¹ ((ω⁻¹ : P.weylGroup).val.toHom.coweightMap
            (D.datum.weightMap χ))

end Langlands.Endoscopy.Cover
