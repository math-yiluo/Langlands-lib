# Picard component classes of modifications at a formal disc

`Langlands.Ngo.Hitchin.DiscLoopClassStatement` isolates the gluing map on
geometric loops used to compare local and global component calculations.
The motivation is the compatibility of the two sequences in the proof of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3,
printed pp. 72–73, used for the component sheaves of §5.5, p. 98.
This is a derived statement about modifications and makes no assertion
about the identification of the local components with coinvariants.

Let $X$ be a smooth separated geometrically connected curve over a field $k$.
Fix a `NeutralKernel.Support` for a commutative group scheme on $X$, a point
$v$ of its finite exceptional set and a `Disc` centred at $v$. In particular
the coordinate is defined over $k$. The support specifies the mark and disc.
The groups used for the modifications can vary independently of it.

The statement asks for a `LoopClassMap` on this disc. For every smooth affine
commutative group scheme $J$ on $X$, this gives a group homomorphism from
the $k$-valued loops of the pulled-back group to `picardComponents X J`,
written multiplicatively in the codomain. Every loop admits a modification
of the trivial torsor on the complement of $v$ with the given transition on
the punctured disc. The disc frame equals the transition acting on the
complement frame. The map must give the class of **every** torsor admitting
such frames, so these conditions determine its values uniquely. Integral
sections map to the identity. Changing the structure group on a loop must
give the same class as extending the global torsor by that homomorphism.
