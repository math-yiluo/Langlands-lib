# Frobenius valuations from ranks of Lie projectors

`Langlands.AbelianScheme.fieldFrobeniusLieRank` proves `FieldFrobeniusLieRankStatement`. Let $A$ have dimension $g$ over a field of $q=p^r$ elements, with an action of the integers of a number field $L$ of degree $2g$. Assume $\pi\in\mathcal O_L$ acts as the $q$-power Frobenius. Fix a prime $w$ over $p$ and an element $x$ idempotent modulo $p$ whose residue is one precisely at $w$ among the primes above $p$. Let $d$ be the rank of the image of $x$ on global Lie sections. We prove
$$v_w(\pi)^{e_w f_w}=v_w(q)^d$$
for the multiplicative valuation of `HeightOneSpectrum`, where $e_w$ and $f_w$ are the ramification index and inertia degree.

The local degree calculation motivating the statement is explained in [the statement page](FieldFrobeniusLieRankStatement.md). The proof here uses two finite kernels over the given field and compares upper bounds on their orders. It requires no lift of $A$.

## Isolating the prime

By [FullActionDegree](FullActionDegree.md), nonzero integers in $L$ act by isogenies of degree equal to their absolute ideal norm, and $N((\pi))=q^g$. In particular $\pi\ne 0$, and $\pi$ divides a power of $p$ since its ideal contains its norm. Write $m$ for the multiplicity of $w$ in $(\pi)$. By [FrobeniusPrimePart](FrobeniusPrimePart.md), taking a positive power gives
$$\pi^n=ab,\qquad (a)=w^{nm},\qquad a\mid(1-x)^i,\qquad b\mid x^j.$$

## Two sharp bounds

Apply [LieProjectorBound](LieProjectorBound.md) to $a$ with $x$ and to $b$ with $1-x$. For either factor its kernel has trivial $q^n$-power Frobenius by [FrobeniusKernelBound](FrobeniusKernelBound.md). Each element of the augmentation ideal thus has vanishing $q^n$-th power. By [AugmentationBound](AugmentationBound.md) the coordinate algebra is spanned by bounded monomials in lifts of a cotangent basis. By [KernelLieSections](KernelLieSections.md) the size of this basis equals the dimension of the kernel's Lie sections, which inject into those of $A$. Divisibility places the image inside the corresponding projector range.

The two projector ranks sum to $g$, so
$$N((a))\le (q^n)^d,\qquad N((b))\le (q^n)^{g-d}.$$
The product of the left sides is $N((\pi))^n=(q^g)^n$, equal to the product on the right. A strict first inequality would give a strict product inequality since the second upper bound is positive. Thus $N(w)^{nm}=(q^n)^d$. Using $N(w)=p^{f_w}$ and cancelling $n$ gives $f_w m=rd$. The multiplicity of $w$ in $(p)$ is $e_w$, so `valuation_of_prime_part` gives the displayed multiplicative identity.
