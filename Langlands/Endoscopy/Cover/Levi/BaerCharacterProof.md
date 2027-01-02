# Character descent for a disjoint union

`Langlands.Endoscopy.Cover.baerCharacter` proves `BaerCharacterStatement`
from [BaerCharacter](BaerCharacter.md). Write $A_\pm,B_\pm,D_\pm$ for the
covers of $T(F)$ attached to the two summands and their union, and $p_A,p_B,p_D$
for their projections. The comparison gives a map

$$m:A_\pm\times_{T(F)}B_\pm\longrightarrow D_\pm.$$

## Descent and the freedom in a factorization

`BaerComparison.descentLaws` starts with a continuous character $\rho$ of
the fibre product. If $\rho$ is genuine on each separate sign, its value on
the diagonal sign $(a,a)$ is $a^2=1$. By `Laws` these elements exhaust the
kernel of $m$. Thus `MonoidHom.liftOfSurjective` gives a character $\theta$
on $D_\pm$ with $\theta\circ m=\rho$. The quotient topology gives continuity,
and surjectivity gives uniqueness. Since $m$ carries each separate sign to
the corresponding sign in $D_\pm$, testing the first sign proves genuineness
of $\theta$, and testing both proves the converse implication for a pullback.

Apply this to the product of the two characters pulled back by the continuous
coordinate projections. For genuine $\alpha,\beta$ there is a unique genuine
$\theta$ satisfying

$$\theta(m(x,y))=\alpha(x)\beta(y).$$

The three projected points coincide, so twisting the factors by ordinary
characters $\xi,\xi_B$ twists the product by $\xi\xi_B$. In particular,
opposite twists preserve it. Conversely, fix another factorization
$(\alpha',\beta')$ of the same $\theta$. By `ParameterTorsor.characterEquiv`
for the exact sequence of $A_\pm$, there is a unique $\xi$ with
$\alpha'=\alpha\cdot(\xi\circ p_A)$. This equivalence descends the ratio
$\alpha'/\alpha$ along $p_A$. Now $(\alpha',\beta\cdot(\xi^{-1}\circ p_B))$
also has product $\theta$. For each $y$ choose $x$ with $p_A(x)=p_B(y)$ and
cancel $\alpha'(x)$ in the two product identities. This forces
$\beta'=\beta\cdot(\xi^{-1}\circ p_B)$.

## Characters attached to data

`BaerComparison.dataLaws` uses `CoverDatum.characterFormulas` for each datum,
with the open quotient property of `forgetLift` supplied by `IsDoubleCover`.
Each inclusion into the partition is injective and commutes with the Galois
action and negation. Hence the stabilizers of an index and of its opposite
pair agree with the respective stabilizers in the union. The subgroups
`fieldUnits` and `pairUnits`, symmetry, and the norm predicate are therefore
unchanged. This transports the character identities, the quadratic or trivial
restriction, and continuity on the index field to each summand.

By `baerCoordinates` the maps `A.present` and `B.present` are surjective.
Represent any pair over the same point by two full tuples with signs $a,b$.
The comparison's `join` presents their image under $m$ by a tuple with sign
$ab$. Its `products` identity splits the orbit product of the full χ-data
into the products on the two restrictions. Multiplying by $ab$ and regrouping
gives exactly the two `HasChiCharacter` values multiplied together. For
ζ-data, start at any $t\in T(F)$, lift it to both covers, and again join the
tuples. All three `HasZetaCharacter` values use the same $t$ and omit the
signs, so the full ordinary character is $\nu=\xi\xi_B$.

For a change from $\chi$ to $\chi'$, the quotient $\zeta=\chi'/\chi$ is
continuous ζ-data. Take the three ordinary characters just described for
this family. Since $\chi\zeta=\chi'$, `CoverDatum.character_twist` gives

$$\theta'=\theta\cdot(\nu\circ p_D)=\theta\cdot((\xi\xi_B)\circ p_D).$$

These arguments apply to any comparison satisfying `Laws` under the field
and torus hypotheses of the statement. In characteristic zero with a common
splitting field, `doubleCover` supplies the three cover properties and
`baerDecomposition` supplies a comparison satisfying `Laws`. Applying the
same arguments gives the existence clause.

## Relation to the sources

The two sign tests and the diagonal quotient occur in Kaletha,
*On L-embeddings and double covers of tori over local fields*, AJM 148
(2026), Remark 6.4.6, pp. 1284–1285. The orbit products and the rule for
a change of χ-data come from §3.2, Definition 3.2.1 and Fact 3.2.2,
pp. 1240–1241 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).
The ambiguity above is the torus character version of the opposite twists
in the remark.

The proof of Theorem 4.7.1 in Fintzen–Kaletha, *Supercuspidal representations
and types via double covers and the Fourier–Weil representation*, §4.7,
p. 66 (`fintzen-kaletha-fourier-weil-2611-31396-v1`, SHA-256
`d21ac661480aae60dc0e15241516088e2c4011b3f3fefa9b67461265983961a2`),
uses this product with the internal roots and their complement. The result
here takes a signed partition as input. The pullback description of the
complementary character and the value on the unramified splitting are
separate steps in that application.
