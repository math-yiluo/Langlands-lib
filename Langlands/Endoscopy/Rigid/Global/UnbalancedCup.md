# Unbalanced cup product in degrees three and minus one

This is the inhomogeneous formula of Kaletha, *Rigid inner forms of real
and p-adic groups*, §4.3, pp. 581–582, in the degrees used to define
$\Theta_{E,S}$ in *Global rigid inner forms*, §3.2. Let $\pi:G\to Q$ be
a homomorphism to a finite group and let $A,B$ be multiplicative abelian
$G$-modules. A `CupPairing` gives homomorphisms $L_q:A\to B$, encoding
the translates of the degree $-1$ input after pairing, with

$$
 L_{\pi(\sigma)q}({}^\sigma x)={}^\sigma L_q(x),\qquad
 \prod_{q\in Q}L_q(x)=1.
$$

For $f:G\times Q\times Q\to A$ the cochain `cup` is

$$
 c(\sigma,\tau)=\prod_{r\in Q}
 L_{\pi(\sigma)\pi(\tau)r}(f(\sigma,\pi(\tau),r)).
$$

`cup_cocycle` assumes the inhomogeneous three-cocycle identity, with the
last two arguments in $Q$. It contracts the identity over its last
variable. The constant term disappears by the norm condition. For the
translated term one reindexes the product by left multiplication, and
for the term acted on by $\sigma$ one uses equivariance. This gives the
two-cocycle identity. When $f(1,1,r)=1$, `cocycle` packages the result
as a normalized cocycle.

If $f/f'$ is the differential of $k:Q\times Q\to A$ in the same mixed
variables, `cup_change` contracts that equation to give
$c(\sigma,\tau)b(\sigma\tau)=b(\sigma)\,{}^\sigma b(\tau)c'(\sigma,\tau)$,
where `oneCochain` is $b(\sigma)=\prod_r L_{\pi(\sigma)r}(k(\pi(\sigma),r))$.
When $\pi$ and each $f(-,q,r)$ are locally constant, the cup product is
continuous by finiteness of $Q$. The comparison cochain is continuous
under the assumption on $\pi$ alone.
