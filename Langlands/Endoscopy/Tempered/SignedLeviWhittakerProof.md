# Proof of Whittaker normalization for the shifted signed Levi operator

The theorem `signedLeviWhittaker` proves
`SignedLeviWhittakerStatement`. The proof has three parts: the two
degree bounds, the scalar of the extension, and invariance of an
inducing Whittaker functional. It uses `signedWhittaker`
(module `Langlands.Endoscopy.Tempered.SignedWhittakerProof`),
`LeviFactors.scalarAt_sign`
(module `Langlands.Endoscopy.Classification.LeviSignedTraceProof`) and
`outerPairing` (module `Langlands.Endoscopy.Tempered.OuterPairingProof`).

## Degree bounds

The private lemma `signedDegrees` treats the list $l$ of the block
dimensions `B.C.dim (p.gl j)`. Each entry is the product of two
positive integers (`B.C.lPos` and `B.C.arthurPos`), and the list is
nonempty because `0 < p.t`. So its sum is positive. The degree
balance `p.balance` reads
$$
\deg x.G = \deg p.\mathrm{residual}.G + 2\sum l .
$$
This gives `p.residual.G.Smaller x.G`. Each single dimension is at most
the sum (`List.le_sum_of_mem`), so `B.C.dim (p.gl j) < x.G.degree`
for every `j`. Both strict inequalities are proved with `omega`.

## The scalar of the extension

The residual group is strictly smaller and the residual parameter is
tempered, so the residual ECR2 hypothesis applies to `p.residual`.
With the signed lifts, the involutive automorphisms, the product
identity for the word `z` and the common pairing over the class $c$ of
$k$, `LeviFactors.scalarAt_sign` gives
`R.ScalarAt p U z.toWeyl (mkQ z.s₀) c (B.sign p.residual k z.s₀)`.
So the extension is $q$ times `U.levi z.toWeyl c`, where
$q =$ `B.sign p.residual k z.s₀`. This is the third conclusion.

## The residual branches

The private lemma `signedResidualFix` shows that every residual
Whittaker functional $\ell$ for $(H,\xi)$ on the representation of the
occurrence $k$ satisfies
$$
\ell\circ\bigl(q\,\rho(\epsilon)\bigr)=\ell .
$$
It treats the two branches of `SignedResidualGeneric`.

* Identity branch: here $\epsilon = 1$ and $z.s_0$ lies in the plus
  subgroup. If $\ell = 0$ there is nothing to prove. Otherwise the
  functional space is nontrivial, so the hypothesis gives $q=1$, and
  $\rho(1)$ is the identity.
* Outer branch: even orthogonal type, a paired packet, $z.s_0$
  outside the plus subgroup, $\epsilon$ an outer involution, matched
  detecting tests, and exactly two generic occurrences. This is the
  list of hypotheses of `outerPairing`. Together with temperedness,
  `sArthur = 0` and residual ECR2, it gives the identity directly.

## Invariance of an inducing functional

Fix $\Omega$ in `functionals A χ (R.linear.inducing p c)`. Let $V$ be
the residual model on $c$ with representation $\rho$.

For a residual vector $y$, the functional $b \mapsto \Omega(b\otimes y)$
on the GL tensor product has every slice in the Whittaker line of its
block. To see this, take a vector of the subgroup `N (p.gl j)`. By
hypothesis it lifts to an element of $A$ that is `Pi.mulSingle` in the
GL coordinate and $1$ in the residual coordinate, and $\chi$ takes the
block character there. The equivariance of $\Omega$ at this element,
`Induction.BinaryTensor.external_tmul`,
`FiniteTensor.external_mulSingle` and
`FiniteTensor.map_slot_tprod_update` reduce the action to the single
slot $j$. In strictly smaller degree each line has dimension one and is
fixed pointwise by `U.T`, and all block degrees are strictly smaller.
So `signedWhittaker` shows that this functional is invariant under
`U.signed z.toWeyl`.

For a GL vector $b$, the functional $y\mapsto\Omega(b\otimes y)$ is a
residual Whittaker functional for $(H,\xi)$. This uses the lift of $H$
into $A$ with trivial GL coordinate.

Now unfold `Transfers.Operators.shifted` and replace the extension
using the scalar comparison. On $b\otimes y$,
$$
\Omega\bigl(\mathrm{shifted}(b\otimes y)\bigr)
= q\,\Omega\bigl(U_{\mathrm{signed}}b\otimes\rho(\epsilon)y\bigr)
= q\,\Omega\bigl(b\otimes\rho(\epsilon)y\bigr)
= \Omega(b\otimes y).
$$
The second equality is GL invariance applied to the residual vector
$\rho(\epsilon)y$. The third is `signedResidualFix` applied to the
residual functional of $b$. `TensorProduct.ext'` extends the equality
from pure tensors to the whole tensor product, which proves the last
conclusion.
