# Conjugacy classes of Levi elements meeting a twisted unit coset

`Langlands.Endoscopy.Weighted.LeviUnitClassStatement` states assertion (1)
of W4 §5.4, p. 153, for a group acting on a twisted space, with the
properties of the hyperspecial data that its proof uses as hypotheses.

## Definitions

For `B : TwistedSpace G X`, a subgroup $H\le G$ and a point
`origin` $=\dot\delta$, `twistedCoset B H origin` is the set
$H\dot\delta=\{h\dot\delta : h\in H\}$. Conjugation is the right action
`TwistedSpace.conj` $g\cdot x=g^{-1}xg$.

## The statement

Let $K,U,M\le G$ and $\dot\delta\in\tilde G$, and put
$\tilde K=K\dot\delta$, $\tilde M=M\dot\delta$ and
$\tilde K_M=(K\cap M)\dot\delta$. Assume:

1. $\dot\delta$ normalizes $K$, $U$ and $M$ in the sense
   $\dot\delta H\subseteq H\dot\delta$ for $H=K,U,M$;
2. $M$ normalizes $U$;
3. (Iwasawa decomposition) every $g\in G$ is a product $kum$ with
   $k\in K$, $u\in U$, $m\in M$;
4. (good position) if $u\in U$, $m\in M$ and $um\in K$, then $m\in K$.

Let $\delta,\delta_0\in\tilde G$ with $\delta_0\in\tilde M$, and suppose
that for every $g\in G$ with $g^{-1}\delta g\in\tilde K$ also
$g^{-1}\delta_0 g\in\tilde K$. If the $G$-conjugacy class of $\delta$
meets $\tilde K$, then the $M$-conjugacy class of $\delta_0$ meets
$\tilde K_M$: there is $m\in M$ with $m^{-1}\delta_0 m\in\tilde K_M$.

Taking $\delta_0=\delta$ for $\delta\in\tilde M$ gives the same conclusion
for $\delta$ itself.

## Source and application

The source is J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), `waldspurger-2009-twisted-weighted-fl`,
SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§5.4 (1), p. 153: for $\delta\in\tilde M(F)_c$ whose $G(F)$-conjugacy class
meets $\tilde K$, the $M(F)$-conjugacy class of $\delta_{p'}$ meets
$\tilde K_M$. The data are those of §2.1, p. 122: $G=G(F)$, $M=M(F)$,
$(K,\tilde K)$ a twisted hyperspecial group with
$K_M=K\cap M(F)$, $\tilde K_M=\tilde K\cap\tilde M(F)$, and the element
$\dot\delta\in\tilde K_M$ fixed there, so that $\tilde K=K\dot\delta$,
$\tilde M(F)=M(F)\dot\delta$ and $\tilde K_M=K_M\dot\delta$. The group $U$
is $U_{P_0}(F)$ for the parabolic $P_0$ with Levi component $M$ used in the
source's Iwasawa decomposition $G(F)=KU_{P_0}(F)M(F)$, and hypothesis 4 is
the consequence of $K$ being in good position relative to $M$ that the
source uses (the Levi component of an element of $K\cap P_0(F)$ lies in
$K_M$). The hypothesis on $\delta_0=\delta_{p'}$ is the first step of the
source's proof: $g\delta_{p'}g^{-1}=(g\delta g^{-1})_{p'}$ lies in
$\tilde K$ when $g\delta g^{-1}$ does.

The source uses (1) to discard the pairs $(y,X)$ of the descent
parametrization whose component $y$ is not surviving: the $p'$-part of
$\phi(y,X)$ is $y\eta y^{-1}$, so if the $G(F)$-class of $\phi(y,X)$ meets
$\tilde K$, then the $M(F)$-class of $y\eta y^{-1}$ meets $\tilde K_M$.
Verifying the hypotheses for the actual hyperspecial data and the
$p'$-part is separate from this statement.
