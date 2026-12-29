# A quasi-split inner identification over the algebraic closure

`quasiSplitInnerIdentification` proves
`QuasiSplitInnerIdentificationStatement` for every connected reductive
$G$ over an arbitrary field $F$. The isomorphism goes from the quasi-split
model $J$ to $G$ over $\bar F$, as required by `InnerIdentification J G`.

Apply `Langlands.GroupScheme.quasiSplitInnerFormExistence` to $G$. Its
witness $Q$ supplies $J = Q.\mathrm{model}$, the proof `Q.isQuasiSplit`,
and a local group isomorphism `Q.localIso` from $J$ to $G$ over a finite
Galois extension $E/F$. Choose an embedding $j:E\hookrightarrow\bar F$
by `IsAlgClosed.lift`. Refining `Q.localIso` along `embPoint Q j` gives
$\psi$ on all schemes over $\bar F$. Its map on geometric points is
`Q.localIso.toFun (embPoint Q j)`.

The discrepancy cocycle in $Q$ takes values in the adjoint quotient of
$J$. For each $F$-automorphism $\sigma$ of $\bar F$,
`TwistedElliptic.InnerFormCochain.liftCochain` lifts the cocycle value at
$(j,\sigma\circ j)$ to a point $v\in J(\bar F)$. The lemma `comp_localIso`
in the same namespace combines naturality with the discrepancy equation to give
$$
  \sigma(\psi(x))=\psi\bigl(v\,\sigma(x)\,v^{-1}\bigr)
  \qquad (x\in J(\bar F)).
$$
Choose $u=\psi(v)\in G(\bar F)$ before choosing $x$. Since $\psi$ preserves
products and inverses, the right side is $u\,\psi(\sigma(x))\,u^{-1}$.
Thus the same $u$ works for every $x$, which proves `InnerIdentification.inner`.
