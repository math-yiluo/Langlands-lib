# The Whittaker line on a product of essentially tempered blocks

For a $p$-adic field $F$, let $D$ be a block decomposition of $N>0$.
Choose an irreducible tempered representation $\pi_i$ for each block and
an arbitrary complex number $s_i$. The representation `induced` is the
normalized induction from the standard upper parabolic of the product
of $\pi_i|\det|^{s_i}$.

`TemperedInductionWhittakerStatement` says that the Whittaker functionals
on this induction form a line. More precisely, for each nontrivial unitary
additive character $\psi$ of $F$, there is a nonzero functional $\Omega$
such that every functional for the same datum is a complex multiple of
$\Omega$. The subgroup is the upper unitriangular group and its character
is $u\mapsto\psi(\sum_{j=1}^{N-1}u_{j,j+1})$, expressed as
`entrywiseCharacter ψ.complex N`.

This is a derived input to the normalization in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §1.4, p. 18 and
§3.3, p. 66. There the functional is on the standard module before
descent to the irreducible quotient. The statement allows any order and
any complex shifts because tempered genericity, invariance of the
Whittaker character under determinant twists, and Whittaker heredity
apply to all of them. In the standard module application the real parts
are weakly decreasing. The statement imposes no genericity condition on
the Langlands quotient.
