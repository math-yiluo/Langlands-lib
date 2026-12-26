# Imaginary twists and conjugation for bounded parameters of real classical groups

`Langlands.Endoscopy.Real.TemperedParameter.Transport` adds two compatibilities to the relation "`φ` is a bounded parameter of `π`". That relation is defined in `Langlands.Endoscopy.Real.TemperedParameter.Presentation` as `IsBCParameter`, `IsEvenParameter` and `IsUnitaryParameter`.

- **Twists (proved).** Twisting the inducing data by an imaginary character of the split component shifts the exponents of the block data.
- **Conjugation (stated, not proved).** Conjugating by an element of the general linear group that normalizes the classical group keeps the parameters.

## Imaginary twists

`shiftExp p s` adds `s i` to the real exponent of the `i`-th entry of a family of pairs; `shiftExp_fst` and `shiftExp_snd` evaluate it. The block data with shifted exponents are:

- `BCData.twist D s s'` and `EvenData.twist D s s'`, which shift the exponents $\nu_i$ of the $GL_1(\mathbb R)$ blocks by $s_i$ and the exponents $\nu'_j$ of the $GL_2(\mathbb R)$ blocks by $s'_j$;
- `UData.twist D s`, which shifts the exponents $\nu_j$ of the $GL_1(\mathbb C)$ blocks by $s_j$.

The other fields, and hence the rank and the parity conditions, are unchanged.

`OrthoBlocks.Matches.twist`: suppose `(P, δ, ν)` has the block data `(line, plane, weight)` with split coordinates $x_i,\beta_j$. Let

$$\mu = \sum_i i s_i x_i + \sum_j 2i s'_j \beta_j .$$

Then `(P, δ, ν + μ)` has the block data with exponents $\nu_i + s_i$ and $\nu'_j + s'_j$. The same constituent, weight basis and coordinates serve, because $\nu$ enters the matching only through its expansion in the $x_i$ and $\beta_j$. The factor $2$ is the one of `Presentation`: $|\det|^{i\nu'}$ on the scalars $e^tI_2$ of $GL_2(\mathbb R)$ is $e^{2i\nu't}$. `BCData.Matches.twist` and `EvenData.Matches.twist` are the instances for the block data. `UData.Matches.twist` is the unitary analogue, with $\mu = \sum_j 2 i s_j\beta_j$, from $(z\bar z)^{i\nu}$. `complexDual_add_apply` evaluates a sum in `P.ComplexDual` pointwise.

Such a $\mu$ is imaginary (`re_twist_eq_zero`). The basic-data condition `P.IsBasicData δ ν` does not involve $\nu$. So `InductionStatement` applies to the twisted data, and gives:

- `BCData.isBCParameter_twist`, `EvenData.isEvenParameter_twist` and `UData.isUnitaryParameter_twist`. Given `InductionStatement`, basic data `(P, δ, ν)` with imaginary $\nu$ and block data `D` have split coordinates such that, for every twist $\mu$ as above, every irreducible subrepresentation of $\operatorname{Ind}_P(\delta\otimes e^{\nu+\mu})$ has the parameter of the shifted block data.

On the parameter side, the shifted block data replace the characters $\operatorname{sgn}^{\varepsilon}|\cdot|^{i\nu}$, $|\det|^{i\nu'}$ and $(z/|z|)^k(z\bar z)^{i\nu}$ by their twists by $|\cdot|^{is}$, $|\det|^{is'}$ and $(z\bar z)^{is}$. This is the imaginary twist of the Langlands parameter of the Levi subgroup.

## Conjugation by the normalizer

`NormalizerStatement` covers all three families in `Presentation`. Put $n=m+1$. The ambient group of the matrix $g$ depends on the defining representation.

- For $Sp_{2n}$ and $SO^\eta_{2n}$ it is $GL_{2n}(\mathbb R)$.
- For $SO(n+1,n)$ it is $GL_{2n+1}(\mathbb R)$.
- For $U_N$ it is $GL_N(\mathbb C)$.

Assume $h\in G\iff ghg^{-1}\in G$ and let a complex linear isometric equivalence $e$ satisfy $e\,\pi(h)=\pi'(ghg^{-1})\,e$ for $h\in G$. The conclusion is that every parameter of `π` is a parameter of `π'`.

For $g\in G$ and unitary $\pi$, composing $e$ with the action of $g^{-1}$ gives an ordinary isometric intertwiner, so `IsBCParameter.of_equiv` and its analogues apply. The assertion also covers similitudes of the defining form. In even orthogonal dimension a proper similitude acts through the adjoint group. An improper one composes such an action with a reflection. Already for the split binary torus, swapping the two isotropic lines acts by inversion while the adjoint group is trivial.

Taking $g$ in `ClassicalForm.evenO m (!η) ℝ` gives the case of `ReflectionStatement`, since conjugation by an isometry preserves the form and determinant. AGIKMS, arXiv:2410.13504v3, §1.2 p. 17 gives the semidirect product by the other component. Section 1.5 p. 20 gives the map from special to full orthogonal parameter classes with fibers of size one or two. `StandardParameter.Equiv` allows both components of $O_{2n}(\mathbb C)$. The general normalizer compatibility is an additional assertion motivated by these conventions.

`evenSO_conjugate` proves the membership biconditional for these isometries. The forward direction uses closure of the isometry group and multiplicativity of the determinant. Applying that direction to the inverse and cancelling proves the reverse direction. `reflection_of_normalizer` specializes the even orthogonal clause of `NormalizerStatement` with this biconditional. The module leaves `NormalizerStatement` itself as a proposition to prove.
