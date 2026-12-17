# Finite unramified quotients in common coordinates

Let $K/F$ be the extension of a `TameFrame` with residue identification
over $k$. Fix a finite group $\Gamma$. For quotient maps $\pi$ of the
absolute Galois group and $\pi_0$ of $\operatorname{Gal}(\bar k/k)$
onto $\Gamma$, `TameFrame.MatchesQuotient` asks that
$$\pi(g)=\pi_0(\gamma)$$
whenever $g|_K=\sigma$ and $(\gamma,\zeta)$ are coordinates for
$\sigma$ in the sense of `TameOperator.Realizes`. Restriction here
means equality on every element of the embedded subfield.

`TameQuotientStatement` asserts the following two directions.

* For a surjective $\pi$ with open kernel containing inertia there is
  a unique matching surjective $\pi_0$ with open kernel.
* For a surjective $\pi_0$ with open kernel there is a unique matching
  surjective $\pi$ with open kernel containing inertia.

The groups carry the Krull topology. The open kernel condition expresses
continuity for the finite discrete target. This is the finite quotient
form of the identification of the unramified Galois group by the
residue coordinates in Waldspurger, *Endoscopie et changement de
caractéristique. Intégrales orbitales pondérées*, §1.4, p. 1758,
and the description of restriction in *Endoscopie et changement de
caractéristique*, §1.3, preprint p. 7. It keeps the quotient map itself
in order to compare actions of a single group on a root datum.
