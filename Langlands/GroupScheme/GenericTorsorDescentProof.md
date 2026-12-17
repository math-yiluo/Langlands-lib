# Descent from a cover that is a torsor on a fibrewise dense open

`Langlands.GroupScheme.SchemeAction.genericTorsorDescent` proves
`GenericTorsorDescentStatement` from `Langlands.GroupScheme.GenericTorsorDescent`.
Write $p\colon X\to S$ for the smooth family, $\pi\colon P\to X$ for the finite
flat map and $U\subseteq X$ for the open where the action satisfies `IsTorsorOn`.
The argument works over arbitrary $S$, including nonreduced schemes.

## Generizations and surjectivity

Every fibre of $p$ is locally Noetherian because it is locally of finite type
over a field. By `scheme_genericPoints_mem_dense_open`, the inverse image of
$U$ contains the generic point of every component of each fibre.
`fibreGenericPoints_subset_iff` then gives `FibreGenerizationDense`.
Thus every $x\in X$ has a generization $x'\in U$ in the same fibre. The image
of $\pi$ contains $U$ by the first clause of `IsTorsorOn` and is closed by
finiteness. It contains $x'$ and therefore $x$, proving surjectivity.

## Schematic density after flat pullback

`FibreGenerizationDense.schematicallyDominant_preimage` proves that for every
flat $q\colon Y\to X$ the inclusion $j\colon q^{-1}U\hookrightarrow Y$ has
zero kernel ideal sheaf. The proof is local and requires no quasi-compactness
of $U\hookrightarrow X$.

Cover $Y$ by affine opens $V$ mapping into affine opens $W$ of $X$. Fix a
section $a$ of the kernel on $V$ and a point $y\in V$. For $x=q(y)$ choose
$x'$ as above. Since $W$ contains $x$, it contains $x'$. Choose a function
$b$ on $W$ with $x'\in D(b)\subseteq U$. Its germ at $x$ is a non-zero-divisor
by `regular_germ_of_unit_at_fibre_generization` from
`Langlands.AlgebraicGeometry.FibreDenseOpen`. That lemma uses invertibility
at $x'$ to see that the germ on the fibre at $x$ is nonzero. Smoothness makes
the fibre stalk a domain, and the local flatness criterion lifts injectivity
of multiplication to the total stalk.

Let $d$ be the pullback of $b$ to $V$. Flatness of the stalk map preserves
injectivity of multiplication, so $d_y$ is a non-zero-divisor.
On $D(d)\subseteq q^{-1}U$ the map $j$ induces an isomorphism on sections.
The kernel ideal restricts to zero there, so $a$ becomes zero in the
localization at $d$. The lemma `exists_pow_mul_eq_zero` gives $d^n a=0$
for some $n$. Cancelling $d_y^n$ gives $a_y=0$. This holds at every point
of $V$, proving the desired vanishing.

## The descent equation and the section

Let $\gamma\colon P\to C$ be invariant with $C$ separated over $X$.
On any flat $X$-scheme $R$, two maps $a,b\colon R\to P$ over $X$ differ
on $R\times_X U$ by a transporter from the second clause of `IsTorsorOn`.
Only existence of this transporter is needed. Invariance identifies the two
composites with $\gamma$ on that open. Their equalizer is closed by
separatedness, so schematic density gives equality on all of $R$ by
`SchematicHomEquality.over_hom_ext`.

Apply this to the two projections of $P\times_X P$, which is flat over $X$
by base change and composition. Pulling the resulting equality back along the
universal lift of any pair of maps to $P$ with the same composite to $X$
gives the compatibility required by `EffectiveEpi.desc`. The finite flat
surjection $\pi$ is quasi-compact, so Mathlib's fpqc effective epimorphism
instance applies. It gives $s\colon X\to C$ with $s\circ\pi=\gamma$.
Cancelling $\pi$ in the equation over $X$ shows that $s$ is a section,
and the same cancellation proves uniqueness.
