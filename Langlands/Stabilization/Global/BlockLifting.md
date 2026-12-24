# Lifting through the restricted tensor transfer

`BlockLiftingStatement` gives the reverse range inclusion `FamilySystem.Lifts e`
in the restricted tensor coordinates of
`Langlands.Endoscopy.Global.MatchingTensor`. This is a step from local
surjectivity for a simple datum to projection of a compatible family.
For Arthur see *The Endoscopic Classification of Representations*,
Corollary 2.1.2, pp. 61–62, §3.4 after (3.4.11), pp. 150–151, and the
use in §3.5, p. 163. For Mok see *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, arXiv v5, Proposition
3.1.1(b), (3.1.9), p. 44, and §4.3, pp. 95, 99–100.

## Coordinates and measures

For a finite set \(S\) of finite places take the blocks
\(\{\infty\}\cup S\), where the first entry denotes all infinite places
together. `HeckeData.BlockMaps` specifies linear maps from the joint and
one-place slice spaces to the tests of an orbital family.
`tensor` takes their tensor product at this stage and includes it into
the restricted product using the given reference tests.

`BlockRealization` fixes source and target levels, orbital families
\(X,Y\), a matching matrix, and an exceptional set \(E\) contained in
all the stages under consideration. The matrix inputs require forward
local transfer, determination by regular rows and the unit fundamental
lemma outside \(E\). The resulting quotient map is \(T:X.Q(E)\to Y.Q(E)\).
For source and target Hecke products with tensors \(x,y\), the global
transfer and stable evaluations must be respectively
\[
  R(T([x]))\quad\text{and}\quad R([y])
\]
for the same linear map \(R\) on \(Y.Q(E)\). This is the normalization
assumption on the actual orbital maps. The matching rows use the Haar
coordinates of the matrix. The restriction of indices and any remaining
common measure conversion are part of \(R\). The outside factors of the
Hecke products include the inverse central character as in `RestrictedHecke`.
All quotient comparisons take place inside the restricted tensor product,
so the statement needs no infinite product of numerical orbital values.

## Hypotheses and conclusion

The source has a symmetric test nonzero at the identity. The levels carry
the separation, compatibility and covering data of `ProductLevels`. For
each target slice test one source slice must match it on all regular rows
of the block, including on the whole joint test space at infinity.
Under the indicated Hecke decomposition and assembly results, every
symmetric adelic test at \(e\) has stable evaluations equal to the
transfer of a source test. The forward local inputs alone do not supply
the reverse local lifting hypotheses.
