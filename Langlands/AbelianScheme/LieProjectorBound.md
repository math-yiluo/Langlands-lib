# Bounding a Frobenius factor by a Lie projector

Let $A$ have dimension $g$ over the field $k$ of $q$ elements and a full integral action as in `FullActionDegree`. Write $\rho$ for the action on global Lie sections over $\Gamma(\operatorname{Spec} k,\mathcal O)$. The Lie module has a local basis of size $g$ around the unique point, so this is a basis on the whole base. An element $x$ idempotent modulo the characteristic gives an idempotent $e=\rho(x)$ since the characteristic acts by zero. The ranks of $e$ and $1-e$ sum to $g$ by rank-nullity and $\operatorname{im}(1-e)=\ker e$.

Suppose $\pi$ acts by field Frobenius and $a\ne0$ divides both $\pi^n$ and $(1-x)^j$. The degree formula gives an isogeny for $a$, of degree $N((a))$. The rank of its kernel $G$ is this degree by base change to the identity. By `kernel_frobenius` and `group_bound`, it is at most $(q^n)^{\dim I/I^2}$ for the augmentation ideal $I$ of $G$. By `cotangent_finrank_eq_lie` the exponent is the dimension of the Lie sections of $G$.

The inclusion $i:G\to A$ induces an injection on Lie sections by `lieMap_injective`. Composing $i$ with the action of $(1-x)^{j+1}$ gives the trivial homomorphism by divisibility. Applying the Lie functor gives zero, so the image of the injection lies in the kernel of $(1-e)^{j+1}=1-e$. This is precisely the range of $e$. Comparing dimensions proves `projector_bound`,
$$N((a))\le (q^n)^{\dim\operatorname{im} e}.$$
