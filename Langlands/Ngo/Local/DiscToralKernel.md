# The kernel and cokernel at a regular toral element

`Langlands.Ngo.Local.DiscToralKernelStatement` is a Lie algebra calculation
for the specialization argument in the setting of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.7, pp. 46–47.

Let a split pinned group over a field of good characteristic be given. Over
any extension field $E$, let $T$ be the image of a toral tangent vector whose
associated point has invertible root discriminant. Then the kernel of
$F=\operatorname{ad}(T)$ is exactly the image of the toral Lie algebra and
its dimension is the rank of the character lattice. For every element $v$ of
the positive Borel over $E$ and every toral Lie vector $Y$ in the ambient Lie
algebra, $\operatorname{Ad}(v)Y-Y$ belongs to the image of $F$.

The first assertion comes from differentiating the regular toral centralizer.
For the last assertion, the difference lies in the Lie algebra of the
unipotent radical, where the positive root spaces have nonzero eigenvalues
for $F$. Consequently linear forms annihilating the image of $F$ take the
same value on these two representatives of the cokernel class.
