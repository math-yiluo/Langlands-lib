# The weight label as a determinant

T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), p. 1279, Lemma 6.1.6(2)–(4)
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`),
assigns a character of the abelianization $A=M_{\mathrm{ab}}$ to each
nonzero weight of the connected central torus $Z$ on $\operatorname{Lie}(G)$.

`LeviWeightDatumStatement` asserts existence of this datum over any field
$K/F$ splitting $Z$. For $z:Z\to M$ and $q:M\to A$,
`IsLeviWeightDatum` specifies the action of $\operatorname{Aut}_F K$ and
negation on the actual weight indices and requires

$$
 (q_K\circ z_K)^*D(\beta)=n_\beta\,\beta\quad\text{in }X^*(Z_K).
$$

Here $n_\beta$ is `leviWeightMultiplicity`, the dimension of the Lie weight
space. Its interpretation as a fibre cardinality is in
`LeviWeightFibresStatement`. The equality is integral, without an assumption
that $\beta$ itself comes from $A$. As $D$ is a `CoverDatum` on $A$, the
label map respects the field action and negation, including in the presence
of coincident labels.

The last clause asserts that $V_\beta=\operatorname{Lie}(G_K)_\beta$ is
stable under the adjoint action of $M_K$ through the inclusion in $G_K$,
and gives the identity of algebraic characters on $M_K$

$$
  \det(\operatorname{Ad}(-)|_{V_\beta})=q_K^*D(\beta).
$$

`Lie.stableDeterminantCharacter` is the character of that subspace action.
`Lie.stableDeterminantCharacter_affinePoints` evaluates it as a determinant
on every affine test algebra, giving in particular the pointwise equation
of part (3). The algebraic formulation explains the multiple in part (2).
The determinant descends through the abelianization and a central element
acts by the scalar $\beta$ on all $n_\beta$ dimensions.
