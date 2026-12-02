# Aubert duality exchanges the actual segment endpoints

`Langlands.Aubert.LocalFieldGraded.localFieldSegmentExchange` proves
`LocalFieldSegmentExchangeStatement.{u,v}`. For the actual irreducible
socle and special head of the increasing normalized product of a segment,
write \(z\) and \(s\) for their exact Grothendieck classes. If the segment
has length \(k\) and total rank \(n\), set \(\varepsilon=(-1)^{n-k}\). The
matrix Aubert operator \(D\) and the support-adjusted operator \(I\) satisfy
\[
D z=\varepsilon s,\qquad D s=\varepsilon z,\qquad I z=s,\qquad I s=z.
\]
The identities hold for every `LocalFieldData`, with the endpoint,
finite-length and exactness data quantified in the statement.
[Segment exchange statement](LocalFieldSegmentExchangeStatement.md)

## Equality after full Jacquet restriction

Let \(B\) be the uniform Levi shape with one block per segment member and
let \(j\) be its exact normalized Jacquet map. The proof uses
`Langlands.AllFieldBZ.Classification.segmentFullJacquet` to compute the
socle Jacquet module as the increasing external tensor and the head
Jacquet module as the decreasing external tensor. The two presentations of
normalized Jacquet restriction agree definitionally, so the endpoint
calculation applies to the functor used by \(D\). The increasing tensor
is quasicuspidal by `glCuspidalTensor`, and transport along the actual
block reversal reindexes it to the decreasing tensor.
`localFieldMatrixQuasicuspidalJacquetExchange` computes \(j(Dz)\) as the
class of the transported tensor times \((-1)^{n-B.\mathrm{length}}\).
The transported tensor is equivariantly equivalent to the head Jacquet
module, and \(B.\mathrm{length}=k\), giving \(j(Dz)=j(\varepsilon s)\).
[Full segment Jacquet proof](../../AllFieldBZ/Representation/Classification/SegmentFullJacquetProof.md),
[Endpoint tensor reversal](LocalFieldSegmentExchangeJacquet.md),
[Jacquet models](LocalFieldSegmentJacquetModels.md),
[Signed Jacquet class](LocalFieldSegmentExchangeJacquetClass.md)

## Equality on the constituent support

Choose the supercuspidal representative of the segment beginning from
the socle witness and form its increasing normalized induction \(P\).
Transport the head witness to this same representative with
`segmentInducedIsoOfRepresented`. The socle embeds in \(P\) and the head
is a quotient of \(P\). The head's class, multiplied by \(\varepsilon\),
therefore has factor support inside the constituents of \(P\).
`localFieldMatrixQuasicuspidalCutConstituentSupport` places the
constituents of each normalized induction–Jacquet term on the socle
inside the same support. Applying the Jordan–Hölder factor map termwise
gives the support bound on \(Dz\).
[Aubert class support](LocalFieldMatrixAubertClassSupport.md)

The factor vector of \(Dz-\varepsilon s\) and its negative have this
support bound and zero full Jacquet image. The published theorem
`localFieldSegmentJacquetDetection` makes both vectors effective. Each
coefficient of the difference is therefore zero. The Jordan–Hölder
realization map then gives \(Dz=\varepsilon s\) in the exact
Grothendieck group. [Equality from Jacquet detection](LocalFieldSegmentJacquetClassDetection.md)

## Reverse exchange and support adjustment

`localFieldMatrixInvolutivity` supplies \(D^2=1\). Applying \(D\) to
the first equation and using \(\varepsilon^2=1\) gives \(Ds=\varepsilon z\).
`segmentSocle_hasSupport` and `segmentSpecial_hasSupport` give the
segment support multiset for both endpoints. Its cardinality is \(k\)
with multiplicity, so `supportSign_of_segmentSupport` gives
\(\varepsilon\) on each input. `adjustOperator_irreducible` multiplies
the unadjusted image by that sign, yielding the last two equations.
[Matrix involutivity](General/LocalFieldMatrixInvolutivityProof.md),
[Segment supports](LocalFieldSegmentGrothendieck.md),
[The support adjustment](LocalFieldSupportSign.md)

## Sources

Aubert's Remark 2.2 and proof of Theorem 2.3, printed pp. 2184–2185,
give the sign and the exchange. The Lean proof compares full Jacquet
classes using the matrix form of Theorem 1.7(2) and then uses
Theorem 1.7(3) for the reverse exchange. Aubert's proof of Theorem 2.3
computes the coefficients by an alternating sum on multisegments.
The registered source `aubert-1995-duality` has SHA-256
`57af9c46769f6edd8e142ddaf465e89acfa2f2147db222d26879a28a06df9693`.
[Aubert (1995)](https://www.jstor.org/stable/2154931)

The actual endpoints and their increasing and decreasing Jacquet
tensors are the ones in Zelevinsky's §§3.1 and 9.1, printed pp. 180–181
and 197. The registered source `zelevinsky-1980-induced-ii` has SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Zelevinsky (1980)](https://numdam.org/articles/10.24033/asens.1379/)
