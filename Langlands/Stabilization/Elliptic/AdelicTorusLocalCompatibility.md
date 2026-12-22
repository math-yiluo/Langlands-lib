# Compatibility of the global and local pairings of a torus

`AdelicTorusLocalCompatibilityStatement` gives a product formula for the image of an adelic cocycle under reduction modulo diagonal points. It specializes the comparison in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §2.3, (2.3.1), Lemma 2.4 and Corollary 2.5, printed pp. 376–377, to tori. The local and global isomorphisms in the paper are (1.1.1), p. 368, and (2.1.1), pp. 373–374.

## Local dualities

For each number field $F$, the statement asks for simultaneous families `eF` and `eR` at the finite and real places. At each such place $v$ and for every torus $T/F$ the map

$$
 e_{T,v}\colon H^1(F_v,T)\longrightarrow
 \operatorname{Hom}\bigl(\pi_0(\widehat T^{\Gamma_{F_v}}),\mathbb C^\times\bigr)
$$

is a bijective group homomorphism. The families are indexed by all commutative group schemes over $F$, with the bijectivity, naturality and compatibility conditions imposed for tori. The actions on the geometric cocharacters use the decomposition maps in [adelic localization](AdelicTorusLocalization.md). `LocalComponents` forms the component group of the fixed dual points. `restrictDual` views a globally fixed point as locally fixed, and `localComponent` then takes its component.

`IsNaturalLocalPairing` compares $F$-homomorphisms $f\colon T\to U$ of tori. If $c'$ has a cocycle representative obtained by applying $f$ to a representative of $c$, and $\kappa_T$ is the pullback of $\kappa_U$ along the map $x\mapsto f_{\bar F}\circ x$ on cocharacters, then

$$
 e_{U,v}(c')([\kappa_U])=e_{T,v}(c)([\kappa_T]).
$$

This is the torus functoriality of Theorem 1.2, p. 368.

## Reduction modulo the diagonal

Write $B=\bar F\otimes_F\mathbb A_F$. Take a locally constant cocycle $b$ with values in $T(B)$ and a locally constant cocycle $z$ given by its image in $T(B)/T(\bar F)$. Suppose that $c_v$ are its local classes **before** reduction, in the sense of `IsFiniteComponent` and `IsRealComponent`, and that $c_v=1$ for every finite place outside a finite set $S$. For every globally fixed $\kappa\in\widehat T^\Gamma$ the formula is

$$
 e([z])([\kappa])=
 \prod_{v\in S} e_{T,v}(c_v)([\kappa|_v])
 \prod_{w\ \mathrm{real}} e_{T,w}(c_w)([\kappa|_w]).
$$

The sum of maps in (2.3.1) becomes multiplication of character values. Complex places have trivial local cohomology. The global isomorphism $e$ ranges over all isomorphisms satisfying the graph `HasAdelicTorusValue` from [global torus duality](AdelicTorusDuality.md). That graph uses the positive arithmetic fundamental class and evaluates on the norm-zero cocharacter. The statement does not assert the existence of $e$.

The local families are existential. The formula fixes their product relative to this global convention without identifying each local map with a separately specified cup product. Simultaneously inverting the local values inverts the product, so a reversal of the global pairing convention would require the corresponding change on the local side.
