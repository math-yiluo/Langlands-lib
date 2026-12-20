# The norm character and local duality

`Langlands.Endoscopy.LocalDuality.QuadraticPairingStatement` asks for the
quadratic specialization of the local pairing of T. Kaletha, *Lectures on
the Stable Trace Formula with Emphasis on SL₂*, Example 3.4, p. 61,
Example 3.14, p. 65, Remark 3.27 and (3.5.1), pp. 69–70, and Example
3.37, p. 74 (`singapore-endoscopy-beyond-2024`, PDF pp. 74, 78, 82–83
and 87, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

Let $E/F$ be a quadratic field extension of a nonarchimedean local field
of characteristic zero, $K$ a separable closure of $F$ and $T$ the
norm-one torus. The predicate `IsNormCharacter` says that a character
$\chi:H^1(F,T)\to\mathbf C^\times$ satisfies
$$
\chi(\partial t)=\begin{cases}
1 & t\in N_{E/F}E^\times,\\
-1 & t\notin N_{E/F}E^\times.
\end{cases}
$$
Here $\partial$ uses the [norm boundary](NormBoundary.md) with left
cocycles. The statement requires existence and uniqueness of this
character. It gives two equivalent tests for an arbitrary character.

* In the chart $\mathbf Z\to X_*(T_K)$ inverse to evaluation at either
  embedding $E\hookrightarrow K$, it satisfies
  [`IsKappaCharacter`](KappaCharacter.md) for $n\mapsto(-1)^n$.
* Its graph on all classes and values is the [evaluation cup](TorusCup.md)
  `HasTorusValue` at [`quadraticKappa`](QuadraticKappa.md).

The identification is forced by [local duality](TorusDuality.md).
There are two fixed dual points, and the cohomology group identified by
the boundary with the norm quotient has order two. The point $-1$ must
therefore correspond to the unique nontrivial character.
