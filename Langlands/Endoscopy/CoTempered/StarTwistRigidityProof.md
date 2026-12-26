# Comparing the two Frobenius spectra

`Langlands.Endoscopy.CoTempered.starTwistRigidity` proves
[`StarTwistRigidityStatement`](StarTwistRigidity.md) in every universe `u`,
under the hypotheses of that statement and no others. The statement is a
character lemma for the comparison of infinitesimal parameters in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§7.1–7.5.
The proof below compares Frobenius eigenvalues. It is not a proof taken from
that source.

## Setting

Write $W$ for `weilSubgroup F E` and $\theta_b$ for the trace function of the
chosen representative of an irreducible class $b$. The hypotheses
`StarBoundedCharacter b` and `StarBoundedCharacter c` provide positive
integers $n,k$ and $l,t$ and homomorphisms
$r\colon W\to\mathrm{GL}_n(\mathbb C)$ and $s\colon W\to\mathrm{GL}_l(\mathbb C)$
with relatively compact images (`BoundedOnWeil`), such that
$\operatorname{tr} r(w)=k\,\theta_b(w)$ and $\operatorname{tr} s(w)=t\,\theta_c(w)$
for all $w$. Let $\chi$ and $\xi$ be the $i$-th and $j$-th powers of the
half-norm character `(artinNorm F E).halfCharacter`, and assume that
`twistBasisEquiv χ b = twistBasisEquiv ξ c`. The multiplicities $k$ and $t$ may
differ.

## The character of a twist

`StarBoundedCharacter.trace_twist` shows that, for every continuous character
$\chi$ of $W$, the trace of the representative of `twistBasisEquiv χ b` at $w$
is $\chi(w)\,\theta_b(w)$. The underlying class of `twistBasisEquiv χ b` is the
twist by $\chi$ of the class of the representative of $b$
(`underlyingClass_twistBasisEquiv`, `twistClass_classOf`). The two
representatives are therefore isomorphic, and isomorphic representations have
the same trace (`traceFunction_eq_of_equiv`). The operator of the twist at $w$
is $\chi(w)$ times the original operator, whose trace is $\chi(w)$ times the
original trace.

## The twisting characters have equal norms

For an invertible matrix $A$, a positive integer $m$ and a unit $z$, the private
multiset `roots A m z` consists of the roots of the characteristic polynomial
of $A$, each multiplied by $z$, with every element repeated $m$ times. It does
not contain $0$, because $\det A\neq 0$ is the product of the roots. By
`trace_pow_eq_sum_roots_charpoly_pow` its $N$-th power sum is
$m\,z^N\operatorname{tr}(A^N)$.

Fix $w\in W$. In the private lemma `StarBoundedCharacter.norm` the multiset $R$ built from
$r(w)$, $t$ and $\chi(w)$ is compared with the multiset $S$ built from $s(w)$,
$k$ and $\xi(w)$. Each matrix is thus repeated according to the multiplicity
on the opposite side. For every $N\geq 0$,
$$
p_N(R)=t\,\chi(w)^N\operatorname{tr} r(w^N)=tk\,\chi(w^N)\,\theta_b(w^N),\qquad
p_N(S)=kt\,\xi(w^N)\,\theta_c(w^N).
$$
By the trace formula for twists, these are $tk$ times the traces at $w^N$ of
the representatives of `twistBasisEquiv χ b` and `twistBasisEquiv ξ c`. They are
equal by hypothesis. Neither multiset contains $0$, so
`Cohomology.Weights.multiset_eq_of_eventual_powerSums_eq` (with bound $0$)
gives $R=S$.

Every root of the characteristic polynomial of $r(w)$ has absolute value
$1$, and the same holds for $s(w)$. This is the private lemma
`StarBoundedCharacter.unit`. Since the
image of $r$ has compact closure, `WeilSpectrumProof.exists_core_of_isCompact`
gives a positive definite Hermitian inner product on $\mathbb C^n$ that every
$r(w)$ preserves. A root of the characteristic polynomial is an eigenvalue of
$r(w)$, and `WeilSpectrumProof.norm_eq_one_of_hasEigenvalue` shows that an
eigenvalue of an operator preserving such a product has norm $1$.

Since $n>0$, the characteristic polynomial of $r(w)$ has degree $n$ and
splits over $\mathbb C$. It therefore has a root $a$. Then $\chi(w)a\in R=S$,
so $\chi(w)a=\xi(w)d$ for a root $d$ of the characteristic polynomial of
$s(w)$. Taking norms, with $|a|=|d|=1$, gives $|\chi(w)|=|\xi(w)|$.

## The exponents and the classes

Let $q$ be `residueCardinality F E`. The private lemma
`InitialWeights.power` computes
the norm of the $i$-th power of the half-norm character at the Frobenius
element `parameterFrobenius F E` as $\sqrt q^{\,i}$. Evaluation at a fixed
element is a homomorphism from the group of characters to $\mathbb C^\times$,
so it commutes with integral powers. `BlockGamma.half_on_frobenius` gives the
value $\sqrt q$ of the half norm at a geometric Frobenius.

In `starTwistRigidity`, the equality of norms at this Frobenius element gives
$\sqrt q^{\,i}=\sqrt q^{\,j}$. The residue cardinality exceeds $1$
(`residueCardinality_gt_one` for `fieldData F E`), so $\sqrt q>1$, and integral
powers of $\sqrt q$ are strictly increasing (`zpow_right_strictMono₀`). Hence
$i=j$. The two twisting characters then coincide, and since
`twistBasisEquiv χ` is an equivalence, it is injective, which gives $b=c$.
