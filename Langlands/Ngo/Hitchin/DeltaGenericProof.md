# Vanishing of δ on the greatest normalization stratum

`Langlands.Ngo.Hitchin.deltaVanishesOnTopStratum` proves
`DeltaVanishesOnTopStratumStatement` from `Langlands.Ngo.Hitchin.DeltaGeneric`.
This is the reduction of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemme 5.6.4 (p. 101), with the existence of a smooth cameral fibre over a
geometric point of the pointed base as a hypothesis. The proof uses the
normalization quotient from §5.1 to show that **every cameral fibre over the
greatest stratum is smooth** at the geometric point used to evaluate δ.
It does not need the Chevalley rank formula for the auxiliary group scheme
\(E\), antitonicity of δ, or the bound on the group order.

## How smoothness reaches the stratum

Write \(U\) for the generically regular open, \(g:B\to U\) for the forgetful
map from the pointed base and \(p:N\to U\) for the universal normalization
parameter. Write \(f:Y\to U\) for the cameral family before splitting.
`cameralCover_isGenericallyEtaleCurveCover` supplies the curve cover
hypotheses. In particular \(f\) is proper and flat. The base \(U\) is open
in a Noetherian scheme, so \(f\) is locally of finite presentation.

In `smooth_on_top`, the open \(V=\texttt{smoothBaseOpen}(f)\) has the
following property by `smoothBaseOpen_iff`. For any map \(a:T\to U\),
the family pulled back to \(T\) is smooth exactly when the image of \(a\)
lies in \(V\). The given smooth point therefore makes \(g^{-1}(V)\)
nonempty. If \(i\) is greatest, the frontier condition gives
\[
  \overline{\{b\mid\operatorname{label}(b)=i\}}
    = \{b\mid\operatorname{label}(b)\le i\}=B .
\]
Thus \(g^{-1}(V)\) meets the stratum. The given point itself may lie on
another stratum.

For the integral piece \(B_i\to B\), `stratum_parameter` takes
\[
  R=\big((N\times_U B)\times_B B_i\big)_{\mathrm{red}} .
\]
The finite surjective radicial map to \(B_i\) gives irreducibility by
`StratifiedMonodromy.irreducibleSpace_pullback_inclusion`. Reduction preserves
the underlying space. The resulting map \(r:R\to N\) has the property that
the image of \(p\circ r\) contains \(g(b)\) for each \(b\) of label \(i\).
Consequently the inverse image of \(V\) in \(R\) is a nonempty open.
Universality supplies a simultaneous normalization over \(R\), and
`IsGenericallyEtaleCurveCover.reducedCurveFamily` gives the required
projective flat family of reduced curves. Pasting pullback squares shows
that its geometric fibres over this open are smooth.

## Why the normalization is an isomorphism over R

`smooth_of_normalization` treats a reduced curve family \(y:Y'\to R\)
with simultaneous normalization \(\xi:Z\to Y'\). Set
\[
  Q=\operatorname{coker}(\mathcal O_{Y'}\longrightarrow \xi_*\mathcal O_Z),
  \qquad M=y_*Q .
\]
By `normalizationQuotientDirectImage`, \(M\) is locally free and its
pullback to a geometric point is the direct image of the corresponding
fibre normalization quotient. On a smooth geometric fibre, regularity
implies normality. The identity is then a normalization, so uniqueness
of normalization on the Noetherian fibre identifies the given
normalization with an isomorphism. Its quotient vanishes.

`zero_of_locallyFree` now shows \(M=0\). Every trivializing neighborhood
meets the nonempty open of smooth fibres by irreducibility. Pullback to
a geometric point there gives a zero free module sheaf with the same
index set as the trivialization. Each index would split off the unit
sheaf, whose global sections over the field are nontrivial. Thus the
index set is empty and the restriction vanishes. These neighborhoods
cover \(R\).

In `iso_of_directImage_zero`, the scheme-theoretic support of \(Q\)
is finite over \(R\). Faithfulness of affine pushforward on quasi-coherent
modules on this support gives \(Q=0\). Flatness and geometric reducedness
over the reduced irreducible base give reducedness of \(Y'\).
The finite surjection \(\xi\) is therefore schematically dominant.
On affine opens of \(Y'\), its map on sections is injective by dominance
and surjective by the vanishing of the cokernel and quasi-coherence.
This proves that \(\xi\) is an isomorphism. Since \(y\circ\xi\) is smooth,
so is \(y\).

Applying `smoothBaseOpen_iff` again puts the entire image of \(p\circ r\)
in \(V\). In particular, for each \(b\) of label \(i\), the geometric
point over \(g(b)\) defined by an algebraic closure of its residue field
has smooth cameral fibre.

## From smoothness to the equivariant defect

`smooth_fibre_comp` uses pullback cancellation to see that the map from
the split fibre to the preceding fibre is a base change of the étale map
`splitCameralFst`. The split fibre is thus smooth over the field and normal.
In `defect_zero` the identity normalization with the fibre action itself
as lift realizes the value zero in `fibreNormalizationDefects`. Indeed,
the quotient has zero global sections, so tensoring with the dual of the
base-changed lattice and taking invariants still gives a zero space.
Its dimension is zero, hence the infimum in `fibrewiseNormalizationDefect`
is zero. This is precisely `deltaAtPoint` for `cameralDelta` at \(g(b)\),
the defect in Ngô's Corollaire 4.9.4 (p. 70).
