# The quotient map in the MVW argument

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, Theorem C.4.4(2), p. 175, uses the
MVW involution in the case of multiplicity two. Write $N$ for the induction
with segment $[-x,x-1]$ and $P$ for the standard module with segment
$[1-x,x]$, both with the same tempered tail. The argument below uses only
the following isomorphisms, so also applies when the inductions have been
rearranged.

For a topological group automorphism $\theta$, `twistedDual` is the pullback
of the smooth contragredient by $\theta$. `MVWExchange` assumes that this
operation fixes the admissible irreducibles up to isomorphism and takes $N$
to the underlying representation of $P$ up to isomorphism. Both are inputs.
The definition `StandardModule` includes the simple head property. The
argument does not construct $\theta$ or establish the isomorphisms for a
particular parabolic.

For an inclusion $i:z\hookrightarrow N$, `quotient` constructs the surjection

$$P\simeq \theta^*N^\vee \longrightarrow \theta^*z^\vee\simeq z.$$

Surjectivity in the middle follows from extension of smooth functionals
across $i$, using cofinality of compact open subgroups of the local group.
Pullback keeps the linear map. If the original map is only known to be
nonzero, `head` uses irreducibility of $z$ to get injectivity, then identifies
the kernel of the surjection with the head kernel. This gives equality of
irreducible isomorphism classes $[z]=P.\mathrm{label}$ while retaining the
inclusion into $N$.
