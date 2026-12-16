# Schemes whose points are sections of module sheaves

Let $Y$ be a scheme and $E_i$ ($i\in\iota$) sheaves of modules on $Y$. For a
scheme $T$ over $Y$, `PulledSection M T` is the group of global sections of the
pullback of $M$ to $T$. For a morphism $g:T'\to T$ over $Y$,
`PulledSection.map M g` restricts such a section to $T'$: it pulls the section
back along $g$ with `sectionPullbackLE` and then identifies $g^*(T\to Y)^*M$ with
$(T'\to Y)^*M$ through `Scheme.Modules.pullbackComp` and
`Scheme.Modules.pullbackCongr` applied to the commuting triangle of $g$.

A `LinearStructure C E` on a scheme $C$ over $Y$ consists of a bijection, for every
$T$ over $Y$, between morphisms $T\to C$ over $Y$ and families
$(s_i)_{i\in\iota}$ of pulled sections of the $E_i$ on $T$, together with the
naturality condition that precomposing a point with $g:T'\to T$ corresponds to
restricting each $s_i$ with `PulledSection.map`.

For a finite locally free $E$, the geometric vector bundle
$\operatorname{Spec}_Y\operatorname{Sym}(E^\vee)$ carries such a structure; this
file does not construct it. The structure is the form in which the sections of
the twisted Chevalley scheme $\mathfrak c_D$ of Ngô Bảo Châu, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), are
computed when $\mathfrak c$ is an affine space with $\mathbb G_m$-weights $e_i$:
the points of $\mathfrak c_D$ are families of sections of $D^{\otimes e_i}$,
or more generally of $F_i\otimes D^{\otimes e_i}$ after an outer twist.

The file contains two definitions and one structure, and no theorems.
