# The twisted square of an invariant pairing

`Langlands.Endoscopy.Parameter.TwistedSquareStatement` describes the twisted
endoscopic datum that a semisimple twisted centralizer element of a (possibly
reducible) conjugate-self-dual parameter determines.

## Setting

`ConjugationData Γ` (module `Langlands.Endoscopy.Parameter.ConjugateDuality`)
consists of an automorphism `c` of `Γ` and an element `d` with `c d = d` and
`c (c x) = d⁻¹ x d`. For a Weil group $W_F$ and a quadratic extension $E/F$, take
$\Gamma=W_E$, $c$ conjugation by an element $w_c\in W_F\smallsetminus W_E$ and $d=w_c^2$.
For $E=F$, $c=\mathrm{id}$ and $d=1$. A representation
`ρ : Γ →* GL (Fin N) ℂ` is a parameter of $\mathrm{GL}(N,E)$, and
`IsInvariantPairing D ρ B` says that the bilinear form `B` on $\mathbb C^N$ is
nondegenerate and satisfies

$$
B\bigl(\rho(c\,g)x,\ \rho(g)y\bigr)=B(x,y)\qquad(g\in\Gamma).
$$

Such pairings are the twisted centralizer elements of the parameter. In Arthur,
*The endoscopic classification of representations*, §1.2 (pp. 7–12), for
$E=F$ an element $\tilde s=s\rtimes\hat\theta$ with
$\hat\theta(g)=J\,{}^tg^{-1}J^{-1}$ centralizes $\phi$ exactly when
$A=(sJ)^{-1}$ is the Gram matrix of an invariant pairing. Mok, *Endoscopic
classification of representations of quasi-split unitary groups*, §2.2,
(2.2.3)–(2.2.8), and §2.4 give the conjugate-dual version.

## The statement

The **twisted square** of `B` is the endomorphism `S` with

$$
B(Sx,\,y)=B\bigl(y,\ \rho(d)x\bigr)\qquad\text{for all }x,y .
$$

For $E=F$ and $B(x,y)={}^txAy$ this is $S={}^tA^{-1}A$. It is the twisted square
$\tilde s^2=s\,\hat\theta(s)\in\operatorname{Cent}(\phi)$ written in the
coordinates of `B`, up to transpose-inverse and the sign of the pinning
matrix $J$. The proposition asserts:

1. `S` exists and is unique.
2. Every `S` with the defining property commutes with every `ρ g`.
3. `S` preserves `B`: $B(Sx,Sy)=B(x,y)$.
4. Eigenspaces for eigenvalues $a,b$ with $ab\ne1$ are `B`-orthogonal.
5. If $Sx=\varepsilon x$ then $B(y,\rho(d)x)=\varepsilon B(x,y)$ for all $y$.
   On an eigenspace for $\varepsilon=\pm1$ the pairing therefore has the parity
   equation of `HasParity` with sign $\varepsilon$.
6. For $\varepsilon=\pm1$, the pairing satisfies
   $B(x,y)=\varepsilon B(y,\rho(d)x)$ for all $x,y$ exactly when $S=\varepsilon$.
7. If `S` is semisimple (`Module.End.IsSemisimple`), `B` pairs the
   $a$-eigenspace nondegenerately with the $a^{-1}$-eigenspace. A vector of the
   $a$-eigenspace orthogonal to the whole $a^{-1}$-eigenspace is zero.

## The induced datum

Let `S` be semisimple, as it is for a semisimple $\tilde s$, and write $V_a$
for its eigenspaces. By 2, each $V_a$ is a subrepresentation, and by 4 and 7,

$$
\mathbb C^N=V_{1}\oplus V_{-1}\oplus\bigoplus_{\{a,a^{-1}\},\ a\ne\pm1}\bigl(V_a\oplus V_{a^{-1}}\bigr),
$$

an orthogonal sum. `B` is nondegenerate of parity $\pm1$ on $V_{\pm1}$ by 5 and 7.
For $a\ne\pm1$ the spaces $V_a$ and $V_{a^{-1}}$ are isotropic and in perfect
duality. So the connected centralizer of $\tilde s$ is a product: one
general linear group $\mathrm{GL}(V_a)$ for each pair $\{a,a^{-1}\}$, and the
connected isometry groups of $B|_{V_1}$ and $B|_{V_{-1}}$ (Arthur §1.2,
pp. 11–12). The Lean statement proves the decomposition, not this
identification of the centralizer. Hence:

* the datum is **simple** (a single classical factor, Arthur's
  $\tilde{\mathcal E}_{\rm sim}(N)$) exactly when $S=\pm1$, by 6;
* it is **elliptic** exactly when every eigenvalue of `S` is $\pm1$;
* it is **composite** (two classical factors, of opposite parities) when both
  $V_1$ and $V_{-1}$ are nonzero and there are no other eigenvalues;
* any eigenvalue $a\ne\pm1$ gives a factor $\mathrm{GL}(V_a)$, and the datum
  is not elliptic.

For an irreducible parameter, Schur's lemma forces $S=\pm1$, and the datum is
simple.

## Sources

Arthur, *The endoscopic classification of representations*, §1.2, pp. 7–12
(the Schur argument ${}^tA=cA$, twisted endoscopic data
$\tilde{\mathcal E}_{\rm ell}(N)$ and $\tilde{\mathcal E}_{\rm sim}(N)$);
Mok, *Endoscopic classification of representations of quasi-split unitary
groups*, §2.2, (2.2.3)–(2.2.8), and §2.4, pp. 19–21.
