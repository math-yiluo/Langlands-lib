# Aubert duality on the positive cone and cuspidal derivatives

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, Lemma C.2.3, pp. 168–169,
compares the derivative at $\rho$ before Aubert duality with the derivative
at ${}^c\rho^\vee$ after duality. The application to almost supercuspidality
appears just after Definition 7.2.1, p. 122.

`SignedJacquet` records inputs on additive Grothendieck groups. At an
irreducible $p$, the signed group operator $D$ and the signed Levi operator
$L$ satisfy $r D[p] = w L r'[p]$ with normalized Jacquet maps $r,r'$ and
transport $w$ between associated Levi groups. The other inputs identify
$D[p]$ up to sign and give the action of $w L$ on each integral multiplicity
coordinate up to sign. `a` indexes the unsigned Aubert permutation across
ranks. `b` indexes the transported GL duality, taking the chosen cuspidal
class to its conjugate contragredient. `SignedJacquet.multiplicity` evaluates
the displayed identity at $(b\rho, a q)$. The two unsigned multiplicities
are natural numbers, so equality up to sign proves equality even if one is
zero. This argument uses no choice of compatible signs.

`aubertAction` extends `a` linearly to finite sums with natural multiplicities.
Given the two derivative projections on irreducibles, `AubertDerivative.of_signed`
gives $A(Fv)=G(Av)$ for every finite-length class. Here $A$ is `aubertAction`,
$F$ the first derivative at $\rho$ and $G$ the first derivative at $b\rho$.
`of_multiplicity` also allows the signed comparison to be applied separately
at each rank. The proof extends the coordinate calculation by linearity.
`power`, `power_zero_iff` and `power_single_iff` retain the undivided powers,
including the factorial in any single highest-derivative term. `symm` reverses
the identity and `comp` iterates across different cuspidal classes.
`reduced_iff` transports simultaneous vanishing along an equivalence of
index sets, in particular the conjugate duality on nonunitary classes.

The argument applies to the full even orthogonal group when these inputs
are supplied for that group. It does not derive its signed Jacquet comparison
from a connected-group identity. The actual Aubert signs, Jacquet maps,
projection to cuspidal coordinates and identification of the index sets are
representation-theoretic inputs.
