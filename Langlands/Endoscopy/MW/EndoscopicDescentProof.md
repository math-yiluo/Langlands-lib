# Proof of endoscopic descent

`Langlands.Endoscopy.MW.endoscopicDescent` proves
[`EndoscopicDescentStatement`](EndoscopicDescent.md).

Apply the second part of [`twistedMatrixCentralizer`](TwistedCentralizerProof.md)
to the semisimple twisting matrix $D.s$. The inclusion under conjugation
is `EndoscopicDatum.s_conj_mem_dual`, and
`D.dual_eq` identifies the connected centralizer with the endoscopic dual.
This gives algebraicity and the absence of nontrivial normal unipotent
subgroups. Now [`matrixDescent`](MatrixDescentProof.md) uses the
finite Weil descent hypothesis and `D.split` to supply a pinned group
with matrix representation $R$, a finite Galois extension $K/F$, an action
$t$ on the based root datum and a quasi-split $F$-group $H$ with pinned
dual comparisons.

For each Weil element separately, multiply its section lift on the left by
the correction $R(x)$ supplied by matrix descent. The correction belongs to
the kernel, so the product still lies above the same Weil element and now
implements the pinned action. The lemma `realize` restricts $R$ along the
inverse of the pinned comparison $e$. Writing $\widehat H_d$ for the
canonical dual of the datum $d$, the new representation is
$R\circ e^{-1}$ on $\widehat H_d$. `range_restrict_inv` preserves its image
and `implements_restrict_inv` transports the conjugation identities. This
works over $K$ and for every geometric pinning in the comparison. At the
geometric level the action of $\rho(w)$ is inflated by restriction
to $K$, so the same argument supplies implementing lifts. The proof
chooses the lifts point by point, without asserting multiplicativity.

To obtain rational splittings, `rational_of_vectors` uses uniqueness of
normalized root homomorphisms from `SimpleTitsComparison` and
`SplitPinning.rootMapsGaloisCompatible_of_rootVectors` to pass from the
compatible Lie vectors to compatible simple root maps. The pointwise
identity follows from `RootMapsGaloisCompatible.rationalPoints` and
`smul_basePoints`. For simple roots $a$ and $b=\sigma a$, it reads
$\sigma\cdot x_a(c)=x_b(\sigma c)$ on the points after base change for all
parameters $c$. This applies directly to the pinning over $K$.

For a geometric rational splitting, `stable_base` adapts the argument of
`starActionQuasiSplit` to the algebraic closure. Choose a geometric Borel
defined over $F$ with a maximal torus over $F$. After base change, a regular
cocharacter defining the Borel identifies the positive roots of the chosen
base with the roots in the Borel. Their Galois stability gives stability of
the base. Finally `QuasiSplitPinnedRealization.exists_compatibleVectors`
provides a new choice of root vectors to which `rational_of_vectors` applies.
This constructs one rational geometric splitting. The preceding matrix
comparison applies even to geometric pinning data without this property.
