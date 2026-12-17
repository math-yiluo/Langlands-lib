# Restricting a torus pairing to the descended stabilizer

Use the [two-term torus complex](../Principal/TorusComplex.md) $C=[U\to V]$
with differential $d$. Let $j:A\to U$ be an equivariant homomorphism with
$d\circ j=1$, carrying locally constant cochains to regular ones. This is
`KernelTorusMap`. The motivating complex in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.6.3, p. 160, has $U=T_{\rm sc}$,
$V=T_{\rm ad}$ and differential induced by $1-\theta$. Maps with image in
the fixed torus satisfy the kernel condition.

Fix a cycle $y$ of a second complex and a pairing $P$ on representatives
with the multiplicativity and boundary invariance in `TorusComplex.Pairing`.
`KernelTorusMap.character` is the derived homomorphism
$$
 H^1_{\rm lc}(\Gamma,A)\longrightarrow\mathbb C^\times,\qquad
 [z]\longmapsto P((j\circ z,1),y).
$$
The source uses [locally constant first cohomology](../LocalDuality/AbelianH1.md).
The image is a cycle by equivariance and the kernel condition. A change of
representative by $a$ multiplies this cycle by the total boundary of $j(a)$.
Thus the value is independent of the chosen locally constant representative.
Pointwise multiplication of two such representatives gives the product
formula for the character.

Mœglin–Waldspurger use the inverse pairing in the implicit factor. If
$x'(j\circ z,1)=x\,\partial u$ as cycles, `inverse_pair_change` gives
$$
 P(x',y)^{-1}=P(x,y)^{-1}\,P((j\circ z,1),y).
$$
Indeed, evaluate the displayed cycle identity by multiplicativity and drop
the boundary. `inverse_pair_transport` covers exact equality with $x$.
These identities use any pairing with the indicated laws. They leave the
construction of the local duality pairing and the geometric calculation of
$x'$ separate.
