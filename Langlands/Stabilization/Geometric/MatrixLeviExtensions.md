# Elliptic extensions of a fixed Levi datum

Arthur, *On the transfer of distributions. Weighted orbital integrals*,
proof of Lemma 9.2, pp. 91–94, uses (9.14) to pass from conjugacy of
pairs to the action of the stabilizer of the first entry. The same
rearrangement enters *A stable trace formula I*, Lemma 10.2, pp. 133–134.
This module describes the part with both ambient and Levi data elliptic
in the ordinary matrix model. It treats the Levi as fixed throughout.

## Embedded groups and central translates

`LeviPlacement` takes matrix L-groups $G,R$ and an injective homomorphism
of the group of $R$ into that of $G$ over the common Weil group, together
with a standard elliptic datum for $R$. One supplies the embedding for the
chosen Levi. The formal calculations work with any such inclusion and do
not characterize Levi inclusions. The subgroup $\mathcal R'$ and the
parameter $s'_R$ are transported by this inclusion.

An `ExtensionMark` consists of an embedded subgroup and a set of possible
parameters. For $G'$ these are $\mathcal G'$ and $s'Z(\widehat G)$. For
$R'$ the second entry is
$$
s'_R Z(\widehat G) (Z(\widehat R')^\Gamma)^0.
$$
The fixed centre is computed in the Levi coordinates before transport.
`IsExtension` requires ellipticity of the ambient datum, containment of its
set of parameters in the Levi set, and
$\mathcal G'=\widehat G'\mathcal R'$. These are the incidence conditions
of (9.14) in the fixed placement. `Extension` indexes the resulting marks,
so changing a representative without changing its mark leaves the index
unchanged. No existence, finiteness or exhaustiveness assertion for a
particular global list is needed here.

## Conjugacy and weights

`automorphisms` is the subgroup of the ambient dual group stabilizing the
Levi mark under simultaneous conjugation. `orbits` identifies extensions
whose marks are related by such a conjugation. The product condition puts
the embedded dual of $R'$ in every ambient endoscopic dual. Each of its
elements normalizes the ambient endoscopic group and centralizes the
parameter and the ambient centre. Thus `move_inner` proves that it acts
trivially on every extension mark.

`ExtensionMark.fixed_move` proves that conjugation transports the subgroup
of dual elements centralizing the whole embedded group. The ambient group
is preserved by conjugation by its own dual elements. Hence the relative
index defining `barredCentreOrder` is preserved by the same conjugation
on both subgroups. In particular this index is independent of the choice
of a datum with given mark, by taking the identity conjugation.

`weight` uses `Coefficient.iLevi` on an ambient representative and the
fixed Levi datum. Ellipticity reduces it to
$$
\frac{[Z(\widehat R')^\Gamma : Z(\widehat R)^\Gamma]}
     {[Z(\widehat G')^\Gamma : Z(\widehat G)^\Gamma]}.
$$
Here the indices are Lean's subgroup relative indices. The formula
corresponds to the centre factors on p. 94. The numerator is fixed and
the denominator is invariant by `barredCentreOrder_move`, so `orbitWeight`
is well defined on the quotient. This calculation introduces no global
kernel ratio or orbit multiplicity into the individual extension weight.
