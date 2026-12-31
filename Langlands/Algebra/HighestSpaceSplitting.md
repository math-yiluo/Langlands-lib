# Highest spaces of a semisimple module with a weight decomposition

This module is pure linear algebra over Mathlib. It isolates the part of highest-weight theory that is needed to choose matrices implementing a group of automorphisms multiplicatively. It is applied in `Langlands.GroupScheme.Rational.OperatorHighestSpaces` and `Langlands.Stabilization.Elliptic.QuasiSplitRealization.PinnedSplitting`.

## Setting and definitions

Let $k$ be a field, $R$ a $k$-algebra and $M$ an $R$-module, compatibly a $k$-vector space. The data are $k$-subspaces $\mathrm{wt}(\mu)\subseteq M$ indexed by weights $\mu\in\Lambda$, and a relation $r(\mu,\lambda)$, read "$\mu$ lies below $\lambda$".

* `lowerSpace wt r lam` is the $k$-span $\sum_{r(\mu,\lambda)}\mathrm{wt}(\mu)$ of the weight spaces below $\lambda$.
* `highestSubmodule R wt r lam` is the supremum of all $R$-submodules whose underlying $k$-subspace lies in `lowerSpace wt r lam`.
* `highestSpace R wt r lam` is the intersection of `highestSubmodule R wt r lam` with $\mathrm{wt}(\lambda)$.

The structure `IsHighestWeightModule R wt r` collects the hypotheses used below:

* `semisimple`: $M$ is a semisimple $R$-module;
* `indep`: the weight spaces are independent (`iSupIndep wt`);
* `antisymm`: $r$ is antisymmetric;
* `mapsTo`: every $R$-linear endomorphism of $M$ maps each $\mathrm{wt}(\mu)$ into itself;
* `exists_highest`: every simple submodule $L$ has a weight $\lambda$ with $\dim_k(L\cap\mathrm{wt}(\lambda))=1$ and all of $L$ in `lowerSpace wt r lam`;
* `nonempty_linearEquiv`: two simple submodules with such a highest weight $\lambda$ in common are isomorphic.

The model case is the space $M$ of a semisimple representation of a split connected reductive group over $k$, with $R$ its operator algebra, $\mathrm{wt}(\mu)$ the weight spaces of a split maximal torus, and $r(\mu,\lambda)$ meaning that $\lambda-\mu$ is a sum of simple roots. A simple submodule has weights below its highest weight. If it lies in `highestSubmodule R wt r lam`, its highest weight lies below $\lambda$, so by antisymmetry it meets $\mathrm{wt}(\lambda)$ nontrivially only when its highest weight is $\lambda$.

Thus `highestSpace R wt r lam` models the space of weight-$\lambda$ vectors fixed by the unipotent radical $U^+$ of the positive Borel subgroup. For the identification of the $U^+$-fixed space of a simple module with its highest-weight line, see Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Proposition II.2.4(b). The definition here uses only the weight spaces, their order and the $R$-module structure.

## Results

* `mapsTo_highestSpace`: an $R$-linear endomorphism preserving the weight spaces preserves every highest space.
* `mapsTo_highestSpace_of_map`: let $x$ be a $k$-linear map of $M$ that maps $\mathrm{wt}(\mu)$ into $\mathrm{wt}(\sigma\mu)$ for a map $\sigma$ of weights preserving $r$, and maps the underlying space of every $R$-submodule onto that of an $R$-submodule. Then $x$ maps the highest space at $\lambda$ into the highest space at $\sigma\lambda$. The image of `highestSubmodule R wt r lam` is an $R$-submodule inside `lowerSpace wt r (σ lam)`, so it lies in `highestSubmodule R wt r (σ lam)`.

The remaining results assume `IsHighestWeightModule R wt r`.

* `exists_highest_vector`: a simple submodule $L$ with highest weight $\lambda$ contains a nonzero vector $v$ spanning $L\cap\mathrm{wt}(\lambda)$, and $v$ lies in the highest space at $\lambda$.
* `eq_of_mem_highestSpace`: a nonzero vector of a simple submodule that lies in the highest space at $\lambda'$ forces $\lambda'$ to be the highest weight of that submodule. This is the antisymmetry argument above, with `rel_of_mem_lowerSpace`.
* `eq_zero_of_forall_highestSpace`: an $R$-linear endomorphism vanishing on all highest spaces is zero. Its kernel contains a nonzero vector of every simple submodule, hence every simple submodule, hence $M$.
* `exists_linearMap`: let $F_\lambda$ be $k$-linear maps of $M$ with $F_\lambda$ preserving the highest space at $\lambda$. Then one $R$-linear endomorphism agrees with $F_\lambda$ on the highest space at $\lambda$ for every $\lambda$. Write $M=\bigoplus_i A_i$ as an internal direct sum of simple submodules (`IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top`). Each highest space is the sum of its intersections with the $A_i$, by `mapsTo_highestSpace` applied to the projections. If $v_i$ spans the highest line of $A_i$, every vector of the highest space at its weight $\lambda_i$ is the image of $v_i$ under an $R$-linear map $A_i\to M$: on a summand $A_j$ with the same highest weight, use a scalar multiple of an isomorphism $A_i\cong A_j$ from `nonempty_linearEquiv`. Choosing such maps sending $v_i$ to $F_{\lambda_i}(v_i)$ and summing over the decomposition gives the endomorphism.
* For `exists_monoidHom` (splitting of implementers), let a group $\Gamma$ act on $\Lambda$, and let a group $Q$ act faithfully and $k$-linearly on $M$ through $\varphi\colon Q\to\mathrm{End}_k(M)$. Assume that every invertible $k$-linear endomorphism of $M$ lies in the image of $\varphi$. Let $\mathrm{Imp}(e)\subseteq Q$, for $e\in\Gamma$, be nonempty sets with $\mathrm{Imp}(e)\mathrm{Imp}(f)\subseteq\mathrm{Imp}(ef)$ and $\mathrm{Imp}(e)^{-1}\subseteq\mathrm{Imp}(e^{-1})$. Suppose that $\mathrm{Imp}(1)$ is exactly the set of elements acting $R$-linearly and that elements of $\mathrm{Imp}(e)$ map the highest space at $\lambda$ into the highest space at $e\cdot\lambda$. Then there is a homomorphism $s\colon\Gamma\to Q$ with $s(e)\in\mathrm{Imp}(e)$ for all $e$.

## Proof of `exists_monoidHom`

Choose a representative $\bar\lambda$ of each $\Gamma$-orbit in $\Lambda$, an element $\gamma_\lambda\in\Gamma$ with $\gamma_\lambda\cdot\bar\lambda=\lambda$, and $y_\lambda\in\mathrm{Imp}(\gamma_\lambda)$. For $e\in\Gamma$ the element $y_{e\lambda}y_\lambda^{-1}$ maps the highest space at $\lambda$ into that at $e\lambda$, passing through the highest space at $\bar\lambda$.

* Uniqueness: two elements of $\mathrm{Imp}(e)$ acting in the same way on all highest spaces are equal. Their quotient lies in $\mathrm{Imp}(1)$, so it acts by an $R$-linear map $g$, and $g-\mathrm{id}$ vanishes on all highest spaces. By `eq_zero_of_forall_highestSpace` and faithfulness the quotient is $1$.
* Existence: there is $u_e\in\mathrm{Imp}(e)$ acting on the highest space at $\lambda$ as $y_{e\lambda}y_\lambda^{-1}$, for all $\lambda$. Take any $x\in\mathrm{Imp}(e)$. `exists_linearMap` gives $R$-linear maps $z$ and $z'$ agreeing with $x^{-1}y_{e\lambda}y_\lambda^{-1}$ and with its inverse $y_\lambda y_{e\lambda}^{-1}x$ on the highest spaces. Then $zz'=z'z=1$ by `eq_zero_of_forall_highestSpace`, so $z$ is the action of some $w\in Q$. Since $w\in\mathrm{Imp}(1)$, the element $u_e=xw$ works.
* Multiplicativity: $u_eu_f$ and $u_{ef}$ both lie in $\mathrm{Imp}(ef)$. On the highest space at $\lambda$ both act as $y_{ef\lambda}y_\lambda^{-1}$, because $y_{ef\lambda}y_{f\lambda}^{-1}\,y_{f\lambda}y_\lambda^{-1}=y_{ef\lambda}y_\lambda^{-1}$. By uniqueness, $u_{ef}=u_eu_f$.

So $s(e)=u_e$ is the required homomorphism.
