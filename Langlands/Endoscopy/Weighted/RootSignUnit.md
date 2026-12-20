# Signed denominators and a unit outside the norm image

These local calculations concern the denominators of
Mœglin–Waldspurger I.2.2, pp. 32–33, and the unramified choice in
I.6.3, p. 164. For the associated quadratic character see
Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §3.4, p. 7.

Let $L/F$ be algebraic over a complete nontrivially normed ultrametric
field, with the spectral norm on $L$. For a nonidentity involution
$\sigma$ over $F$, `RootCharacter.signed` chooses a nonzero element $a$
with $\sigma(a)=-a$. Take the difference $\sigma(t)-t$ for an element
moved by $\sigma$. When $\sigma$ acts nontrivially on residues, take
$t$ integral with residue moved by $\sigma$. The resulting $a$ is then
a unit of the valuation ring.

Suppose instead that $\sigma$ acts trivially on the finite residue
field and that $2$ is a unit. `exists_fixed_nonnorm` gives a fixed unit
outside the image of $y\mapsto y\sigma(y)$, complementing the
[calculation for nontrivial residue action](RootNorm.md). Indeed the
squaring map on residues identifies $1$ and $-1$, so finiteness gives
a nonsquare $z$. Lift $z/2$ to $w$. Then $w+\sigma(w)$ is fixed and
reduces to $z$. If it were a norm, a preimage would have absolute value
one by invariance of the spectral norm. Reduction would then express
$z$ as a square.
