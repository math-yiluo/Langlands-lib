# Descent of the neutral subgroup index

`Langlands.Ngo.Counting.NeutralTorusIndexStatement` isolates the descent
in the volume comparison of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §8.5.9, p. 160. It uses the group form of the Lang equation
in `CompletedLangStatement`.

The intended $G$ is the common rational centralizer and $H$ its loop
group over the completed unramified field. The comparison map $\iota$
has image the Frobenius fixed points. The map $\varphi$ projects to
the Picard group for the ambient **neutral** model. The larger
geometric integral subgroup $T'$ contains $\ker\varphi$ and has image
the one-dimensional torus $\ker c$ with its prescribed Frobenius
action. Assume Lang surjectivity on $\ker\varphi$.

Let $S,T$ be the inverse images of $\ker\varphi,T'$ in $G$.
The image of $T$ in the Picard group is exactly the rational points
of that one-dimensional torus. Its order gives $[T:S]=q-1$ in the
split case and $q+1$ in the nonsplit case, where $q=\#k$. For every
$Z\le S$ the same factor relates $[T:Z]$ and $[S:Z]$ with Lean's
relative index convention, which assigns zero to infinite index.

The geometric image and the torus coordinate here concern the neutral
integral subgroup. For application with `RootLineCountStatement` one
needs the same Frobenius sign as for the full Picard group. The two
kernel presentations need not be identical. The statement assumes
the geometric input and does not construct the map on centralizer
models.
