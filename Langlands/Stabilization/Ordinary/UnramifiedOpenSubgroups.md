# Finiteness of open subgroups of bounded index containing inertia outside a finite set

The module `Langlands.Stabilization.Ordinary.UnramifiedOpenSubgroups` states the Hermite–Minkowski finiteness theorem for extensions of bounded degree unramified outside a finite set of places, in the language of the absolute Galois group.

## Statement

`UnramifiedOpenSubgroupsFiniteStatement`: let $F$ be a number field with absolute Galois group $\Gamma_F=\mathrm{Gal}(\bar F/F)$ (`Field.absoluteGaloisGroup F`). For each finite place $v$ let `b v : ClosureMap F (AtPlace F (.inr v))` be given; its field `res` is the restriction map $\Gamma_{F_v}\to\Gamma_F$ along an embedding $\bar F\to\bar F_v$ of the algebraic closures over $F\to F_v$ (`ClosureMap` is defined in `Langlands.Stabilization.Geometric.LocalProduct`). Let $V$ be a finite set of places of $F$ and $N\in\mathbb N$. Then the set of subgroups $U\subseteq\Gamma_F$ such that

* $U$ is open and normal in $\Gamma_F$,
* the index of $U$ in $\Gamma_F$ is at most $N$ (`U.index ≤ N`), and
* for every finite place $v$ with $v\notin V$, the image under `(b v).res` of the inertia subgroup $I_v\subseteq\Gamma_{F_v}$ (`inertia v`, from `Langlands.Endoscopy.Global.EllipticData`) is contained in $U$,

is finite. The set $V$ may contain archimedean places; only its finite places play a role.

## Mathematical origin

By infinite Galois theory, $U\mapsto L=\bar F^{U}$ is a bijection from the open normal subgroups of $\Gamma_F$ onto the finite Galois extensions $L/F$ inside $\bar F$, with $[\Gamma_F:U]=[L:F]$.

Let $\iota:\bar F\to\bar F_v$ be the embedding underlying `b v`, let $w$ be the place of $L$ induced by $\iota$ and $L_w=\iota(L)F_v$ the completion. The composite of `(b v).res` with $\Gamma_F\to\Gamma_F/U=\mathrm{Gal}(L/F)$ is restriction to $\iota(L)$; it factors through the surjection $\Gamma_{F_v}\to\mathrm{Gal}(L_w/F_v)$, which maps $I_v$ onto the inertia group $I(L_w/F_v)$, followed by the restriction $\mathrm{Gal}(L_w/F_v)\to\mathrm{Gal}(L/F)$, which maps $I(L_w/F_v)$ isomorphically onto the inertia group $I_w(L/F)$ (Neukirch, *Algebraic Number Theory* (1999), Chapter II, (9.4) and (9.6), printed pp. 169–170). Hence the image of $I_v$ lies in $U$ exactly when $I_w(L/F)$ is trivial, i.e. when $w$ is unramified over $v$. Since $L/F$ is Galois, all places of $L$ above $v$ are conjugate, so this says that $L/F$ is unramified at $v$.

The set in the statement therefore corresponds to the set of finite Galois extensions $L\subseteq\bar F$ of $F$ of degree at most $N$ that are unramified at every finite place outside $V$. For each degree $n\le N$ there are only finitely many extensions of $F$ of degree $n$ unramified outside the finite set of finite places in $V$: Neukirch, *Algebraic Number Theory* (1999), Chapter III, Theorem (2.13), printed p. 203. This gives the statement.

The module states the theorem and does not prove it.
