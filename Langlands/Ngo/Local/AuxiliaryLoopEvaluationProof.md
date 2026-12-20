# Comparing loop values on the two cameral covers

`Langlands.Ngo.Local.auxiliaryLoopEvaluation` proves
`AuxiliaryLoopEvaluationStatement`, the generic coordinate calculation
for the auxiliary embedding in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§3.9.5–6, pp. 51–52.

The proof takes the embedding \(j\) and the smooth quotient map from
`auxiliaryGroupSequence` before choosing the extension field or either
branch. Thus the same maps work for every compatible pair. On the
Laurent series test let \(c\) be the supplied comparison from the
auxiliary cover ring to the original one. For a branch \(y\), the
map `evaluation` first undoes tensor cancellation, then switches the
two tensor factors and applies \(y\). Thus it sends \(f\otimes z\) to
\[
  z\,y(1\otimes \operatorname{cameralFunction}(a,f)).
\]
This follows by applying tensor cancellation to the proposed inverse
image and using linearity over the Laurent series field. The formula
for \(c\) on pure tensors and the branch compatibility hypothesis now
give \(\operatorname{ev}_{y_1}=\operatorname{ev}_y\circ c\) by tensor
induction.

For each character, the definition of the generic evaluation of a loop
uses precisely this ring map on the corresponding coordinate of its
root point. Taking Laurent coefficients commutes with postcomposition
by the embedding by associativity. Apply the equality of ring maps and
then the character formula for the embedding from `auxiliaryGroupSequence`.
Extensionality on units and on characters gives
\[
  \operatorname{ev}_{y_1}(j(b))(q,x)
    = \operatorname{ev}_{y}(b)(q+x)
\]
for every loop \(b\) and every auxiliary character \((q,x)\in Q\oplus X\).
