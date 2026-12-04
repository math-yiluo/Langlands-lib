# Avoiding the zeros of paired relative exponents

Module `Langlands.Global.AdelicRelativeEisensteinAffineExponentAvoidance`, namespace
`Langlands.Global`. It proves `exists_pairedRelativeExponentExceptionalSet_of_affine`, the
finite-dimensional step in the proof of Proposition 5 of E. Lapid, *On Arthur's asymptotic inner
product formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011), §6, printed p. 323
(`lapid-2011-asymptotic-inner-product-truncated-eisenstein`).

## Statement

Let `F` be a number field, `G` a connected reductive group over `F` (`hG`) with maximal split
torus `i : T → G` (`hi`) and generic cocharacter `ν` (`hν`), and let `D` be relative root
reflection data. These give the standard family `StandardParabolicFamily.ofMaximalSplitTorus`.
Let `X` be a finite-dimensional real normed space and `Y` a real subspace of `X`. Let `SQ` be a
set of simple relative roots, defining the standard parabolic `Q`. For every standard index `R`,
let `a R j` (`j < k R`) and `a' R j'` (`j' < k' R`) be real-affine maps from `X` to the complex
parameters of `P_R`.

Assume `hne`: for every `R ≤ Q`, all `j`, `j'`, every `α ∈ SQ` not a simple root of `R`, and
every `H` with `β(H) = 0` for the simple roots `β` of `R`, zero level projection to `𝔞_Q`, and
`β(H) = δ_{αβ}` for the other `β ∈ SQ`, some `x ∈ Y` has
`relativeTruncatedInnerProductExponent … R (a R j x) (a' R j' x) H ≠ 0`.

Then there is `Z ⊆ X` such that `Y ∩ Z` is closed, `Y ⊆ closure (Y ∖ Z)`, and at every
`x ∈ Y ∖ Z` all of these paired exponents are nonzero, for every `R`, `j`, `j'`, `α` and `H` as
above.

In the proof of Proposition 5, Lapid uses the constant-term formula of Proposition 4 and the
inequalities of Lemma 6 to show that no pole equation holds identically. The theorem takes this
nonvanishing as the hypothesis `hne` and supplies the exceptional set. `Y` may be any real
subspace, in particular the pairs with equal central components.

## Proof

Fix `R`, `α` and a pair of labels. The conditions on `H` determine it uniquely if it exists.
The difference of two such vectors annihilates the simple roots of `Q`, so the level projection
to `𝔞_Q` fixes it (`ArthurRelative.levelProjection_eq_projectionOnto`). Its projection also
vanishes, so the difference is zero. With this uniqueness, the finiteness of the standard indices,
of `SQ` and of the label lists gives a finite index set of tests.

Each test `x ↦ relativeTruncatedInnerProductExponent … (a R j x) (a' R j' x) H` is real affine
in `x`, because complex conjugation is real-linear. Its zero set is closed. Restricted to `Y`, it
is nonzero at the witness of `hne`. Its nonzero set is then dense in `Y`. To see this, take a zero
`x` in a nonempty relatively open set. Moving a small positive distance along the segment from
`x` to the witness stays in the open set. There the value is a positive multiple of the witness
value. The finite intersection of these open dense subsets of `Y` is dense. `Z` is the union of
the zero sets. It is closed, so `Y ∩ Z` is closed, and `Y ∖ Z` is dense in `Y`.

Provenance: derived. Lapid's argument says only that the parameters avoid finitely many proper
affine hyperplanes. The theorem makes this precise for affine label families on a real subspace.
