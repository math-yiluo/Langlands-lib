# From affine dimension strata to the codimension of a support

`Langlands.Ngo.Support.deltaRegularity` proves
[`DeltaRegularityStatement`](DeltaRegularity.md). Let \(P\to S\) be a smooth
commutative group scheme of relative dimension \(d\). Write \(\delta_s\) for
the affine dimension of the neutral geometric fibre over \(s\), and
\(S_n=\{s\mid\delta_s=n\}\).

Ngô defines δ-regularity by the inequalities
\(n\leq\operatorname{codim}_S S_n\) in §7.1.5 of
*Le lemme fondamental pour les algèbres de Lie* and gives the criterion
using minima in §7.1.6 (pp. 112–113, `ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The proof below works with sets of scheme points. In particular, the bound
on a support used just after Proposition 7.2.2 (p. 114) follows for any
nonempty subset, without constructing locally closed strata.

## The minimum and the pointwise bound

By `Langlands.AbelianScheme.affineDimensionAt` every point has a unique
affine dimension. If \(Z\) is nonempty, choosing a point in it shows that
some natural number is attained on \(Z\). `Nat.find` applied to this
existence proof gives an attained value \(\delta_Z\) below every other
value. If two numbers have these properties, each bounds the other by
evaluation at a point where the other is attained. This proves uniqueness.

By definition, `schemeCodim` is the infimum of the coheights of the points
in the set, in the extended natural numbers. Thus `isDeltaRegular_iff`
follows from
\[
 n\leq\operatorname{codim}_S S_n
 \quad\Longleftrightarrow\quad
 \forall s\in S_n,\quad n\leq\operatorname{coheight}(s).
\]
For an empty stratum the infimum is infinity and the pointwise condition
is vacuous. Under δ-regularity each \(s\in Z\) satisfies
\[
 \delta_Z\leq\delta_s\leq\operatorname{coheight}(s).
\]
Taking the infimum over \(Z\) proves `IsDeltaRegular.minimum_le_codim`.
In the specialization order on scheme points, generalizations are larger.
A generic point of an irreducible component is maximal, so its coheight
is zero. The pointwise bound forces its affine dimension to vanish.

## Flat pullback and the converse

Let \(b:T\to S\) be flat. The base change clause of `affineDimensionAt`
sends each point of the stratum \(T_n\) of the pulled-back group to
\(S_n\). The inclusion \(T_n\subseteq b^{-1}(S_n)\) suffices for the
locus inequality in `Langlands.AlgebraicGeometry.flatCodimension`, giving
\[
 n\leq\operatorname{codim}_S S_n\leq\operatorname{codim}_T T_n.
\]

For the last two claims assume `AffineDimensionSpecializes P`. A generic
point \(s\) of \(Z\) belongs to \(Z\) and specializes to every point of it.
Consequently \(\delta_s\) is attained and is a lower bound on \(Z\).
Uniqueness identifies every minimum on \(Z\) with this value.

Now assume the minimum inequality on every irreducible closed subset.
For any \(s\in S\), take \(Z=\overline{\{s\}}\), which is irreducible
and closed with generic point \(s\). Since \(s\in Z\),
\[
 \delta_s=\delta_Z\leq\operatorname{codim}_S Z
 \leq\operatorname{coheight}(s).
\]
The pointwise criterion proves δ-regularity. The forward implication is
the bound already proved for arbitrary loci.
