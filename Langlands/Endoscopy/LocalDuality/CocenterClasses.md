# The fundamental group of the cocenter

`CocenterClassesStatement` assumes `TorusFundamentalStatement`. Let $H$ be
connected reductive over a field $F$ with separable closure $K$. Assume the
derived subgroup $D$ is simply connected and $q:H\to T$ exhibits the torus
$T$ as the fppf quotient by $D$. The statement asserts bijectivity of the map
$\pi_1(H)\to\pi_1(T)$ on integral algebraic fundamental groups and of the
induced map on torsion in the coinvariants for $\operatorname{Gal}(K/F)$.
It applies to any such quotient presentation.

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), proof of
Theorem 1.2, p. 369, passes to the quotient by the derived subgroup in the
simply connected derived case. The integral version here concerns arbitrary
fields, independently of the characteristic zero convention on p. 368.
The reason for it is that a maximal torus $A$ of $H$ maps onto $T$ with
torus kernel $A\cap D$. Over $K$ the sequence is exact on cocharacters.
As $D$ is simply connected, the image from this intersection is exactly the
submodule divided out in forming $\pi_1(H)$. The premise identifies the
target and computes the cocharacter map for $A\to T$.
