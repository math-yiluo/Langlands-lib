# Descent of a regular twisted norm

`Langlands.Shimura.ClozelPadicPlace.harrisClozelRegularNormRealization`
proves `HarrisClozelRegularNormRealizationStatement`. The statement page
explains the connection with the rationality input of Clozel (1991),
§4.3, p. 122 and Lemme 4.10, p. 128. Here is a direct matrix argument.

Write $a=\delta\theta(\delta)$ and $\sigma$ for the quasi-split adjoint.
In rank zero the matrix group is trivial. In positive rank,
`regularMatrixCentralizerAlgebra` identifies the commutant of $a$ with
$C=E[X]/(\chi_a)$ by evaluation. This is a reduced commutative étale
algebra of dimension $n$. On it $t(x)=\delta\sigma(x)\delta^{-1}$ is an
involution sending $a$ to $a^{-1}$. Commutativity turns the reversal of
multiplication into multiplicativity. Since $t$ acts on scalars through
$c$, it gives the nontrivial element of a semilinear Galois action.

Galois descent identifies $C$ with $E\otimes_k B$, for $B=C^t$ reduced
of dimension $n$ over $k$. The Artinian decomposition of $B$ gives a
finite product of fields. `exists_adjoin_pi_eq_top` supplies a single
generator, hence a power basis. By
`exists_powerBasis_unitaryRegularRepresentation` and
`mapMatrix_maxWittAdjoint` this gives a faithful matrix representation
$j$ of the tensor product sending $c(z)\otimes b$ to
$\sigma(j(z\otimes b))$. Additivity extends the identity to the whole
algebra. Thus the image of $a$ is unitary. Finally,
`exists_conj_of_adjoin_eq_top` conjugates the original embedding of the
tensor product to $j$ over $E$, so this unitary element represents the
required conjugacy class.
