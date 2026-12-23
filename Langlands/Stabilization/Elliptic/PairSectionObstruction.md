# A section obstruction for the quasi-split unitary group in degree two

`PairSectionObstructionStatement` is an internal test of a splitting assumption in the matrix formulation of [the regular elliptic correspondence](RegularTransfer.md). Its conclusion concerns triples satisfying an **explicit additional section hypothesis**. The unitary example below is a paper verification of the hypotheses. The Lean statement is conditional and does not construct that example.

## What the section would imply

Fix a connected reductive group $G$ over a number field $F$, a [dual model](DualModel.md) $M$ in $L$, a regular pair $p=(z_0,\kappa)$ and $\sigma\in\Gamma_F$ with $\sigma^2=1$. Suppose $\sigma$ acts by $-1$ on the geometric cocharacters of the torus of `z₀.rep`. Let $\rho$ embed $\mathrm{GL}_2(\mathbb C)$ with image exactly $L.\mathrm{dual}$. Assume $(r,\sigma)\in L$, $r^2=1$, and
$$
 r\rho(g)r^{-1}=\rho(\theta(g)),\qquad \theta(g)=\det(g)^{-1}g.
$$
For any elliptic triple $A$ and class $z$ satisfying `ComesFrom M A z p`, suppose there is a homomorphism $s_0:\Gamma_F\to\mathrm{GL}_{L.n}(\mathbb C)$ with $(s_0(\tau),\tau)\in A.D.\mathrm{group}$ for every $\tau$. Then $\kappa=1$ on the cocharacters of the torus in the simply connected cover. Continuity of $s_0$ is unnecessary.

The test comes from the distinction between a lift for each Galois element and a multiplicative choice of lifts. In Kottwitz (1984), (7.1.1), a homomorphism into the outer automorphism group is specified and each value must be induced by some lift. In the proof of Lemma 9.7 in Kottwitz (1986), p. 396, the action on the dual torus supplies these lifts individually. Neither condition requires $s_0$. Two ways of imposing it in a split formulation are worth separating.

* If the embedded extension is an `Endoscopy.Data.EndoscopicDatum` over $\Gamma_F$, the first projection of `EndoscopicDatum.split` gives $s_0$.
* Even without that field, requiring a `DualModel` for $H$ **on this very subgroup** gives $s_0$ from `DualModel.section_exists`. A section in a separate pinned L-group of $H$ does not have this consequence without a compatible homomorphism into $L$ over $\Gamma_F$.

## A rational regular pair

Use $F=\mathbb Q$, $E=\mathbb Q(i)$ and $G=U(\operatorname{diag}(1,-1))$ for $E/F$. Over $\bar F$ the two factors of $E\otimes_F\bar F$ are exchanged by the involution and the second matrix is determined by the first. Projection to the first identifies $G_{\bar F}$ with $\mathrm{GL}_2$. In particular $G$ is connected reductive. The isotropic $E$-line spanned by $(1,1)$ gives a rational stabilizer which geometrically is the Borel preserving a line, so $G$ is quasi-split. The derived group becomes $\mathrm{SL}_2$, simply connected. This verifies the derived hypothesis for every `Choice`, since the derived inclusion represents the derived subgroup and being an isomorphism for a central isogeny can be checked over $\bar F$.

Take the diagonal torus $T=U(1)^2$, the derived inclusion with its identity cover and the point $\gamma=\operatorname{diag}(1,-1)$. Geometrically $T$ is the full diagonal torus. Commutation with $\gamma$ kills both off-diagonal entries over every $\bar F$-algebra since $2$ is a unit. Thus the full scheme centralizer is $T$ by descent. The preimage torus is $T_{\mathrm{sc}}=\{(t,t^{-1})\}$. Complex conjugation $c\in\Gamma_{\mathbb Q}$ acts by $-1$ on $X_*(T)$ and on $X_*(T_{\mathrm{sc}})$. An invariant integral functional on the latter equals its negative and is zero, as required by `IsEllipticTorus`. These choices give a `StrongRepresentative` and hence a stable class $z_0$.

`StrongClass.rep` selects an arbitrary rational representative of that class. The equality of geometric classes gives a geometric conjugator carrying $\gamma$ to the selected point. Its Galois discrepancy lies in $T$, so its restriction to the centralizer descends to an $F$-isomorphism $f:T\to T'$ carrying the points to each other. This is also the assertion of `strongRepresentativeDescent`. The conjugator preserves the geometric derived group. The two covering maps are isomorphisms by simple connectedness, hence $f$ identifies the corresponding preimage tori and their maps into the maximal tori. This transports the action by $-1$ to the exact lattice in the statement.

On $X_*(T)=\mathbb Z^2$ take the character $(m,n)\mapsto(-1)^n$, the dual point $(1,-1)$. It is fixed globally because the action factors through $\operatorname{Gal}(E/F)$ acting by simultaneous signs. Precompose with $f_*^{-1}$ to get a globally fixed point of the selected dual torus. Its restriction to the transported generator $(1,-1)$ of the preimage lattice is $-1$. Thus `torusToKottwitz` supplies a nontrivial $\kappa$ at `z₀.rep`, with the very same point providing all finite and real local lifts. This defines $p$. A scalar dual point $(a,a)$ restricts to $a/a=1$. More generally `toScDual_eq_one_of_central` gives this for any central embedded lift by using the coroot span.

## The ambient matrix model

The involutive automorphism $\theta$ above is $g\mapsto J\,{}^tg^{-1}J^{-1}$ for $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. It fixes the upper elementary root group pointwise. Write $\epsilon:\Gamma_F\to\mathbb Z/2$ for restriction to $E$ and $R$ for the matrix interchanging two blocks of size two. Put
$$
 \rho(g)=\operatorname{diag}(g,\theta(g)),\qquad
 L=\{(\rho(g)R^{\epsilon(\tau)},\tau):g\in\mathrm{GL}_2(\mathbb C),\ \tau\in\Gamma_F\}.
$$
Conjugation by $R$ acts by $\theta$, so this is a subgroup with continuous section $\tau\mapsto R^{\epsilon(\tau)}$ and the required $r=R$ at $c$. Its dual is connected, being the continuous image of $\mathrm{GL}_2(\mathbb C)$, and $\rho$ is injective by the first block. Vanishing off-block entries and $\det(B)C=B$ for the two blocks $B,C$ cut out this image inside $\mathrm{GL}_4$, since both blocks must then be invertible. These are polynomial equations, giving `Algebraic` and ordinary closedness of the dual. The two clopen Galois fibers give closedness of the whole group. A normal unipotent subgroup projects injectively to a normal subgroup of $\mathrm{GL}_2$ consisting of unipotents. A nonidentity one would contain both $I+E_{12}$ and $I+E_{21}$ by conjugation into Jordan form and interchange of basis vectors. Their product has trace three, impossible for a unipotent. This verifies `reductive` even for abstract normal subgroups.

For **each** `Choice` diagonalize its geometric torus in the first projection $G_{\bar F}\simeq\mathrm{GL}_2$ and order the two weight lines. In the resulting cocharacter coordinates use the embedding
$$
 (a,b)\longmapsto\rho(\operatorname{diag}(a,b))=\operatorname{diag}(a,b,b^{-1},a^{-1}).
$$
It is injective, diagonal with integral weights and self-centralizing in the dual by the first block. The geometric root datum has the coordinate pairing, opposite coordinate differences as roots and coroots and transposition as reflection, realized by the permutation matrix. Indeed the diagonal adjoint weights on the two off-diagonal matrix units are the two differences. The dual elementary groups $t\mapsto\rho(I+tE_{ij})$ give both coroot weights. Conversely the derivative at zero of the first block of any polynomial additive one-parameter group in `IsDualRoot` is nonzero. Differentiating the addition law would otherwise give zero derivative everywhere and hence a constant first block, contradicting injectivity. A nonzero weight of this derivative is a coordinate difference. This proves the required equality of root sets.

Over the kernel of $\epsilon$ the cocharacter action permutes the two weight lines in the chosen coordinates. Outside it, unitary descent is inverse transpose followed by inner conjugation, so on the diagonal lattice the action is a permutation times $-1$. Indeed after diagonalization the extra conjugator must normalize the diagonal torus. The contragredient action on dual points is therefore a permutation with simultaneous inversion when $\epsilon=1$. The matrix $R$ already gives inversion followed by transposition. Multiplication by a suitable $\rho$ of a permutation matrix realizes the required action over each $\tau$, as in `IsDualEmbedding`. Finally an isomorphism between two geometric tori in these coordinates comes from conjugation exactly when it permutes coordinates, by the monomial normalizer of the diagonal torus. Its dual pullback is realized by conjugation in $\rho(\mathrm{GL}_2)$ exactly in the same case, by the first block and the faithfulness of the coordinate characters. This verifies both directions of `DualModel.compare` for arbitrary choices.

## Consequence and scope

The explicit section hypothesis would force this $\kappa$ to be trivial. Thus the example obstructs the version of the existence assertion requiring a section of the embedded Galois extension. One can see the individual lift directly. Write $P$ for the transposition matrix. Then $\rho(P)R$ acts on the diagonal dual torus by inversion and squares to $\rho(-I)$. Adjoining this lift over the nontrivial Galois coset to the diagonal torus over the kernel of $\epsilon$ gives an extension with the required inversion action. Its kernel is the connected centralizer of the diagonal point $(1,-1)$, which the lift fixes. The cocycle can be trivial, and the diagonal torus has finite fixed-point group under inversion, giving ellipticity. No adjustment by a diagonal matrix changes that square. The obstruction concerns the section requirement in the translation of the lemma.

## Sources for the comparison

* Kottwitz, *Stable trace formula: cuspidal tempered terms*, `kottwitz-1984-cuspidal-tempered-terms`, SHA-256 `d455f209214e1ffe160042d45456a441edced95587468b4dab118a81e10e3856`, §§7.1–7.6, pp. 629–631, especially (7.1.1), (7.1.2) and (7.4.2).
* Kottwitz, *Stable trace formula: elliptic singular terms*, `kottwitz-1986-elliptic-singular-terms`, SHA-256 `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`, Lemma 9.7 and its existence argument, p. 396.
