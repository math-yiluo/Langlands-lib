# Periodic representatives of unramified cosets

`Langlands.Ngo.Counting.PeriodicCosetsStatement` is an auxiliary result for
the geometric points in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§8.2, especially the coset description in the proof of Lemma 8.2.6 on p. 144.
It isolates the periodicity needed to view a twist as a continuous cohomology
class. It also supplies representatives over periodic subfields for studying
stabilizers.

Let $F$ be a nonarchimedean local field and $L$ the completion of the maximal
unramified extension inside a chosen separable closure. Choose an $F$-isomorphism
$e:L\to E$ to a valued extension that preserves and reflects integrality.
Suppose $e$ intertwines the action of a geometric Frobenius lift with the
$F$-automorphism $\tau$ of $E$. Then $\tau$ preserves and reflects integrality,
and all its fixed scalars lie in the image of $F$.

For an affine group $G$ locally of finite type over $F$, take a smooth integral
model $N$ with geometrically connected fibres. Write $U=N(\mathcal O_E)$ for
its image in $G(E)$ and $\rho$ for the automorphism induced by $\tau$.
`HasPeriodicRepresentatives` says that for every $g\in G(E)$ there is an
$h\in gU$ and some positive $n$ with $\rho^n h=h$. The statement asserts this
property. It further gives pointwise periodicity for any self-map of a set
admitting an injection into $G(E)/U$ intertwining the self-map with $\rho$ on
representatives. There is no claim of a uniform exponent or periodicity of
arbitrary points of $G(E)$.
