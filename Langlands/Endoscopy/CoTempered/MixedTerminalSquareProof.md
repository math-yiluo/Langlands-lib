# Why a terminal sign between Arthur rows squares to one

`Langlands.Endoscopy.CoTempered.terminalSquare` proves
[`TerminalSquareStatement`](MixedTerminalSquare.md). Given two Arthur rows on
$\mathrm{GL}_N(E)$, suppose the actual Aubert complex of the source detects a
terminal sign $\beta$ against the target action. Then $\beta^2=1$. The proof
uses no further relation between the two parameter families.

This is the operator argument behind the definition of $\beta(\psi)$ in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §4.1,
p. 80, between Proposition 4.1.1 and Lemma 4.1.2 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The involutions used here act on vectors. The proof requires no involutivity
result for twisted Aubert duality itself.

## Arthur's action on the standard module and its quotient

In `MixedOperators.ArthurNormalized.op_involutive`, let $W$ be the operator
`r.op.op` on the standard module $M$ of a normalization `r` in positive rank.
It intertwines the action with the pinned twist. Applying the intertwining
identity twice and using `glTwist_involutive` makes $W^2$ an equivariant
endomorphism of $M$.

The irreducible tempered blocks and strictly decreasing real exponents of `r`
form a tempered Langlands datum. The equality
`NormalizedIntertwining.twistedProductInduced_eq_induced_real` identifies
its real-exponent standard module with $M$. The equivalence
`universeLiftStandardModuleEquiv` then puts the blocks in the universe needed
by `TwistedGL.StandardEndomorphism.scalar_standardModule`. The private lemma
`scalar_of_equiv` conjugates the endomorphism by this equivalence and brings
back the scalar identity $W^2x=ax$.

The chosen Whittaker functional $\lambda$ is nonzero and satisfies
$\lambda W=\lambda$. Choose $x$ with $\lambda(x)\ne0$. Then
$a\lambda(x)=\lambda(W^2x)=\lambda(x)$, so $a=1$. The projection $p$ of
`r.standard` is surjective, and `r.induces` gives $A p=pW$ for the quotient
action $A$. Lifting each vector along $p$ proves $A^2=1$ in
`MixedOperators.ArthurNormalized.involutive`.

## Passing from one detecting vector to the square of the sign

`MixedOperators.TerminalSign.sq_eq_one` takes irreducible source and target
representations with involutive actions intertwining the same twist. Write
$Z$ for the actual complex of the finite-length source and $A$ for the target
action. A terminal sign supplies a supporting shape $B$, an intertwiner $t$
from the terminal quotient in degree $m=B.\mathrm{length}-1$, and a vector
$v$ in degree $m$. For $q=t\circ Z.\mathrm{projection}_m$ and the signed
degree operator $T$, detection gives

$$
q(v)\ne0,\qquad q(Tv)=(-1)^m\beta\,A(q(v)).
$$

In particular $t\ne0$, so `GLComplex.resolves_comp` gives a resolution with
terminal map $q$. Irreducibility of the target and equivariance for the same
twist allow `TraceDiagram.op_signed` to extend the identity to every vector.
Apply it at $Tv$. The source involution gives $T^2v=v$ by `Z.laws`, hence

$$
q(v)=q(T^2v)=(-1)^m\beta\,A(q(Tv))=
\bigl((-1)^m\beta\bigr)^2 q(v).
$$

By `smul_left_inj` we can cancel $q(v)$. The degree factor squares to one,
leaving $\beta^2=1$.

`MixedOperators.ArthurRow.terminalSign_sq` obtains both involutions from
`normalized.involutive` using the positive rank of each row. It applies the
preceding result with the rows' irreducibility and twisting identities.
`terminalSquare` specializes this proof to all the binders of
`TerminalSquareStatement.{u,l,uc}`.
