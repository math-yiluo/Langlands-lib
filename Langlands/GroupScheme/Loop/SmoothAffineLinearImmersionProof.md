# Linear immersion for a smooth affine group over a formal disc

`Langlands.GroupScheme.Loop.smoothAffineLinearImmersion` proves
`SmoothAffineLinearImmersionStatement`. For a field $K$ and a smooth affine
group scheme $J$ over $R=K[[t]]$, some natural transformation

$$\operatorname{Gr}_J\longrightarrow\operatorname{Gr}_{\mathrm{GL}_r}$$

is an immersion on affine tests. The Grassmannians here classify torsors on
the disc equipped with a section on the punctured disc. The transformation is
injective on points over every commutative $K$-algebra. Over any affine test
of the target, membership in its image after base change is cut out by
vanishing of an ideal and the condition that a set of elements generate the
unit ideal.

The argument follows the linear reduction in Pappas and Rapoport, *Twisted
loop groups and their affine flag varieties*, Adv. Math. 219 (2008),
Proposition 1.3 and Theorem 1.4, pp. 124–126. It works directly with the
torsor functor.

1. The ring $R$ is a discrete valuation ring. Smoothness gives flatness and
   local finite presentation. `IntegralLinearEmbedding.exists_closedEmbedding`
   supplies a closed embedding $i:J\to G=\mathrm{GL}_m$.
2. `IntegralLinearEmbedding.exists_line_of_pid` realizes $i(J)$ as the
   stabilizer of a coordinate line in a representation of $G$ on all test
   schemes. `exists_lineCharacter` gives the character $\chi$ of $J$ on this
   line. By `CharacterOrbit.graph_closed` and `CharacterOrbit.exists_quotient`,
   $(i,\chi)$ is a closed immersion into $P=G\times\mathbb G_m$ with
   quasi-affine homogeneous quotient. The relevant orbit map sends $(g,a)$
   to $a^{-1}\rho(g)v$ for the chosen basis vector $v$.
3. `linearImmersionOfQuotient` uses
   `mapGroupOfTwists_isImmersionOnAffines_of_quasiAffine` with the twisted
   torsor theorem. This gives the first immersion
   $\operatorname{Gr}_J\to\operatorname{Gr}_P$. In this criterion, a reduction
   of a framed torsor is detected by extension of the projected section from
   the punctured disc into the associated quasi-affine homogeneous space.
4. `blockReductive` proves that $P$ is reductive, giving in particular the
   smoothness and affineness used above. `blockImmersion` applies the
   reductive linear embedding theorem to obtain a closed immersion on affine
   tests from $\operatorname{Gr}_P$ to some $\operatorname{Gr}_{\mathrm{GL}_r}$.
   This leaves $r$ unspecified. `Langlands.affineImmersionComp` composes the
   immersion with the closed immersion.
