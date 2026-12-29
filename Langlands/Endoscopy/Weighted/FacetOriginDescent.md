# Lifting fixed points of the split special fibre to the full fixer

`originSurjective_of_parameters` deduces `OriginSurjectiveStatement` from `OriginFibre.TameParametersStatement`. The key step specific to the grading is `OriginFibre.stable`.

## Galois stability

Let $z$ be fixed by $\theta$ and by twisted Frobenius. Let $x$ belong to its shifted reduction fibre and write $H$ for the group element of the shift. Thus $HxH^{-1}$ is the generic point of an integral section $a$ reducing to $z$.

For a Galois element $\sigma$ realizing a tame operator, `OriginModel.exists_isGaloisImage` gives a section $b$ obtained from $a$ by corrected Galois action. With $D_\sigma=H\sigma(H)^{-1}$, the generic point of $b$ is
$$
D_\sigma\,\sigma(HxH^{-1})\,D_\sigma^{-1}=H\sigma(x)H^{-1}.
$$
Consequently $\sigma(x)$ belongs to the same fibre whenever $b$ also reduces to $z$. This calculation is `smul_mem_fibre`.

* For inertia, `exists_operator` gives an operator whose residue action is trivial by `TameFrame.residueAut_eq_one_iff`. The equality $\theta z=z$ allows `OriginModel.reduce_of_isGaloisImage_inertia` to identify the two reductions.
* Choose a lift $\Phi$ realizing the Frobenius operator. `OriginModel.reduce_conj_frobenius` gives the twisted Frobenius image of $z$ as the reduction of $b$, again $z$. Induction gives stability under every nonnegative power of $\Phi$.

The residue comparison shows that $\Phi$ lifts arithmetic Frobenius. Thus the products $\Phi^n i$ with $n\geq 0$ and $i$ in inertia are dense in the absolute Galois group. By `OriginFibre.isOpen_point_stabilizer` the stabilizer of $x$ is open. Indeed, the coordinate homomorphism of this affine point has values fixed by the fixing subgroup of some finite extension by `IdentityComponent.exists_finite_fixing_algHoms`, and the coordinate description is injective. For any $g$, the open coset $g\operatorname{Stab}(x)$ therefore contains such a product. Its action on $x$ agrees with that of $g$, proving stability.

## Descent

`OriginFibre.fibre_nonempty` gives a geometric lift. The parameter hypothesis now applies to this stable fibre using the normalization of the split chart in the geometric grading. `OriginFibre.TameParameters.exists_fixed` from `FacetOriginAverage` gives a Galois-fixed lift by minimizing displacement and averaging in the tame coordinates. `OriginFibre.exists_fixer_of_fixed` descends it, proves that the rational point belongs to the full fixer and identifies its reduction with $z$.
