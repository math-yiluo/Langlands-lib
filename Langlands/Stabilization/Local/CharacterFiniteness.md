# Finiteness of splitting-field character ratios

At the end of X.7.5, pp. 1235–1236 of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, the characters
on a splitting field are unramified off a fixed finite set. Their ratios
to one of them take values in a fixed finite group. The following is the
arithmetic implication used there, in idèle class coordinates.

Let $E$ be a number field, $C_E$ its idèle class group and $V$ a finite
set of finite places. Write $U_+^V$ for the subgroup of idèles equal to
one on $V$, units at all other finite places, positive at real places and
unrestricted at complex places. For $n>0$ set

$$
 L(V,n)=C_E^n\,\operatorname{im}(U_+^V\to C_E).
$$

`CharacterFiniteness.Statement` asserts that `level V n`, the subgroup
$L(V,n)$, is open and of finite index. It then gives the following
consequence for characters.

Take a commutative group $B$ with a Hausdorff topology, a finite subgroup
$A\le B$ and a homomorphism $\psi:C_E\to B$. Consider the homomorphisms
$\chi:C_E\to B$ satisfying all three conditions below.

* $\chi/\psi$ is continuous.
* $\chi(x)/\psi(x)\in A$ for every $x\in C_E$.
* At each finite place outside $V$, the two homomorphisms agree on the
  image in $C_E$ of the local units under the single-place inclusion.

Every such ratio kills $L(V,|A|)$, and the set `family V A ψ` of these
$\chi$ is finite. This formulation only uses continuity of the ratio.
In X.7.5 the intended $A$ is the image of the fixed dual centre modulo
the connected fixed torus. Identifying the characters of the Weil group
with idèle class characters and deriving their local restrictions from
endoscopic data are separate steps.
