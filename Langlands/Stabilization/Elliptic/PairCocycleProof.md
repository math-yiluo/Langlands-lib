# Local splitting of the cocycle of a Kottwitz element

`pairCocycle` proves `PairCocycleStatement`, the cocycle step of Kottwitz's Lemma 9.7 in *Stable trace formula: elliptic singular terms*, p. 396.

`KottwitzBoundaryProof.exists_lift` gives a lift $u$ of $\kappa$. Equivariance of the coroot map and invariance of $\kappa$ imply that $u(\sigma u)^{-1}$ restricts to the identity on $\widehat T_1$. By the assumed centre criterion,
$$
 c(\sigma)=j\bigl(u(\sigma u)^{-1}\bigr)
$$
is central. Local constancy of the orbit map of $u$ follows from `torusAct_locallyConstant` after writing points additively. Composing with the quotient and embedding gives continuity of $c$.

For $j(v)$ central, choose $g$ above $\sigma$ inducing the Galois action on the embedded torus. Any other lift $x$ differs from $g$ by $g^{-1}x\in\widehat G$, which commutes with $j(v)$. Thus `conj_central` gives $xj(v)x^{-1}=j(\sigma v)$. Taking $v=u(\tau u)^{-1}$ and cancelling $\sigma u$ proves the cocycle identity for every lift.

At each finite and real place the definition of `kottwitzGroup` supplies a local invariant lift $v$ of the same $\kappa$. Its ratio with $u$ gives $z=j(vu^{-1})$ in the centre. For a lift $x$ over $\sigma$ in the decomposition group the same conjugation calculation yields
$$
 xzx^{-1}=j(v(\sigma u)^{-1})=z c(\sigma).
$$
This gives the common local trivialization required by `IsLocallyTrivialAt`.
