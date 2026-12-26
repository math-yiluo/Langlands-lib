# Combining the z-pair correction with the comparison on a torus

`zPairTorus` proves `ZPairTorusStatement`. The calculation follows the
parameter multiplication in Kaletha, *Covers of reductive groups and
functoriality*, §4.5, p. 67.

`ZPairCorrectionStatement` gives a cochain $v$ on the new centre. Its
restriction along $l$ is continuous. Pulling its cochain equation back
along $l$ commutes with the Galois action, and the two resulting labels
agree by the lattice square. Indeed, evaluated on $a\in N$ both labels
evaluate the original cocycle at the same element
$\mathrm{projection}(l(a))=g(f(a))$. This is `square_cochain`.

Apply `AuxiliaryTorusStatement` to this restricted cochain. It gives a
unique genuine $\mu$ on the pullback. For each pair $r,k$ use
`RelativeCharacterStatement` for the unique characters $\chi,I$ and the
auxiliary comparison for the ordinary cocycle $z$ and character identity.
The restriction calculation of `ZPairCorrectionStatement`, using naturality
on the central torus, gives $J(z)(b)=\lambda_1(b)^{-1}$ there. The kernel
formula of `AuxiliaryTorusStatement` now identifies the value of $\mu$ at
$(1,b)$ with this same value. Its restriction to the other kernel is the
sign by genuineness. These are the two conditions on the comparing
character. Applying `RootFactorStatement` to the identity
$\chi(e)J(z)(y)=I(e,x)\mu(x,y)$ gives the result for all genuine pinning
pairings and all scalar normalizations.
