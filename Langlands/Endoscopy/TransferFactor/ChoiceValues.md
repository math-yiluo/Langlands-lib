# Restriction to the simply connected cover and the values ΔI and ΔIII₁

`Weil.Auxiliary.values` supplies the two factors using the same fixed dual point.
It follows the definitions for the simply connected cover in the construction of
Langlands and Shelstad, *On the definition of transfer factors*, §§3.2 and 3.4.

Let $j(t)=s$ be the endoscopic element and let $c_H(w)$ be the endoscopic
χ-representative over $w$. The defining equation for the datum gives
$$
 j((w\cdot t)t^{-1})=c_H(w)s c_H(w)^{-1}s^{-1}=\mathrm{cocycle}(w)^{-1}.
$$
This is central in the dual group. If a central torus element scales the parameter
of a nontrivial dual root homomorphism $u$ by $a$, then $u(ac)=u(c)$ for all
$c\in\mathbb C$. If $a\ne1$, take $c=d/(a-1)$ to get $u(d)=1$ for every $d$,
a contradiction. Thus the quotient $(w\cdot t)t^{-1}$ evaluates to $1$ on each
ambient coroot.

Conjugate the pinned torus of the cover onto the torus above $T$ and transport its
root datum. `scRootPullback` identifies the pulled-back roots and sends the
corresponding coroots to the ambient ones. The pinned coroots span the entire
cocharacter lattice of the simply connected group after base change. Induction on
this span shows that the restriction of $t$ is fixed by $q(W)$. Local constancy
of the lattice action and density of $q(W)$ give invariance under the full Galois
group.

Use the root identification again to pull back the $a$-data. Extend the resulting
function by $1$ off the roots. Equivariance of pullback and compatibility with
negation give the two $a$-data laws. The cocycle of
[ChoiceSplitting](ChoiceSplitting.md) and the fixed restriction give the witness
for ΔI. At the initial image, naturality of the torus inclusion under base change
allows the identity as conjugating point. The constant cocycle $1$ represents the
relative invariant and gives the witness for ΔIII₁ with the same restriction.
