# The compact and discrete coordinates of the splitting group

`GlobalLift.idele_factor` applies the character extension argument of `Character` on
$$
 X=(C_E\oplus I)^J
$$
for a finite index set $J$, a countable discrete abelian group $I$ and the idèle class group $C_E$ of a number field. Denote the projection onto $I^J$ by $d$. The hypotheses on a continuous endomorphism $P$ are closed image, preservation of $\ker d$ and $P^2=nP$ for a positive integer $n$.

The idèle absolute value has a continuous multiplicative section. Take the positive $[E:\mathbb Q]$-th root and insert it at all infinite places by `PositiveRealIdeles.full`. Its absolute value is the desired number by `PositiveRealIdeles.absoluteValue_full`. The compactness theorem `NormOneIdeleClass.isCompact_ker_ideleClass` therefore expresses $C_E$ as a continuous image of a compact group times the positive reals, proving $\sigma$-compactness. Hausdorffness is `LevelFirst.t2_ideleClasses`.

The proof of `split_factor` works more generally for a Hausdorff $\sigma$-compact abelian group with a continuous homomorphism to the positive reals, compact kernel and a continuous homomorphic section. The section and compactness above allow `idele_factor` to apply it to $C_E$.

The subgroup $K$ given by zero discrete component and absolute value one in every coordinate is compact. Set the discrete component to zero and divide each idèle class by the section of its absolute value to obtain a retraction. The endomorphism $P$ carries $K$ into $K$. Indeed, each absolute value after $P$ is a continuous homomorphism to the positive reals, hence trivial on $K$ by maximizing it there and translating a maximizer.

Let $r$ have zero discrete component and apply the section to the positive $n$-th root of each absolute value. For $x\in\operatorname{im}P\cap\ker d$, one has $x-nrx\in K$. Applying $P$ gives $n(x-Prx)\in K$. The discrete component of $x-Prx$ is zero and its absolute values have trivial $n$-th powers, so $x-Prx\in K$. This supplies the remaining hypothesis of `continuous_factor_character`.
