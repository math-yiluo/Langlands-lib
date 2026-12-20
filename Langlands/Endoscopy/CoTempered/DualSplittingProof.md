# Transporting a finite splitting to the dual packet

`Langlands.Endoscopy.CoTempered.dualSplitting` proves both parts of
[`DualSplittingStatement`](DualSplitting.md). The argument starts with the
inclusions and projections in [`Summands`](../Classification/LocalIntertwining.md)
and constructs such maps on the specified images of an additive functor.

## The splitting inside the full subcategory

Write $i_b:U_b\to V$ and $p_b:V\to U_b$ for the original maps. The carrier
$U_b$ may lie in a different universe from $V$. In `summandsOfImages` the
objects of the source category are the representation on $V$ and the
subrepresentations $B_b=\operatorname{im}(i_b)$, all in the universe of $V$.
Their smoothness and membership in the full subcategory come from `DualImages`.

Let $j_b:B_b\to V$ be the inclusion. Corestrict $i_b$ to
$\bar i_b:U_b\to B_b$ and put $q_b=\bar i_b\circ p_b$. The corestriction
intertwines the actions because $i_b$ does. Thus $j_b$ and $q_b$ are morphisms
in the full subcategory. Evaluating on an arbitrary vector $\bar i_c(v)$ of
$B_c$ gives
$$
q_b j_c(\bar i_c(v))=\bar i_b(p_b(i_c(v)))=
\begin{cases}
\bar i_b(v) & b=c,\\
0 & b\ne c.
\end{cases}
$$
The equality on the diagonal uses the retract law, and the other case uses
orthogonality. On $V$ the endomorphism $j_b q_b$ is $i_b p_b$, so their sum
is the identity. `fullHomExt` turns these pointwise equalities into equalities
of morphisms. To evaluate the sum, the proof uses `mapSumApply` for the
inclusion of the full subcategory into smooth representations.

## Applying the functor

Let $e:F(V)\simeq\rho$ and $d_b:F(B_b)\simeq\pi_b$ be the supplied equivariant
identifications. `transportSummands` takes as inclusion and projection
$$
I_b=e\circ F(j_b)\circ d_b^{-1},\qquad
P_b=d_b\circ F(q_b)\circ e^{-1}.
$$
In $P_b I_c$ the middle equivalences cancel. Functoriality gives the identity
when $b=c$, and preservation of zero gives zero otherwise. In the sum of
$I_b P_b$, cancellation of $d_b^{-1}d_b$ leaves the conjugate by $e$ of
$F(\sum_b j_b q_b)$, hence the identity. Here `mapSumApply` uses the additive
map $t\mapsto F(t)y$ for fixed $y$, so the argument works for any finite
index type, including the empty one.

## Residual occurrences and scope

For each occurrence `d` of the packet at `q.residual`, `InductionImages`
supplies `DualImages` for the splitting `St` at its support. The image of the
whole representation is identified with the induction for `p` at the support
of `e₀ (residualEquiv X p Y q h d)`. The image of part `b` is identified with
the model at `(X.packet J).label (Nt.matchOcc ⟨d,b⟩)`. The preceding construction
therefore gives exactly [`DualSplits`](AubertRestriction.md) at `d`.

The motivating comparison is in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §6.3, pp. 107–108, immediately before Lemma 6.3.2 and at
the start of its proof (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
There Aubert duality relates two inductions with at most two constituents.
The theorem isolates the finite direct sum argument. It assumes the functor
and identifications and leaves the comparison of normalized operators and
the sign of their scalars to separate arguments.
