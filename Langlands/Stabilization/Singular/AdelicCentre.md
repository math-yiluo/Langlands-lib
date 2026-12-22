# Nonabelian coefficients of the adelic obstruction

Kottwitz, *Stable trace formula: elliptic singular terms* (1986),
Theorem 2.2, p. 374 and §6.2, p. 382, uses the diagonal map
$$
H^1(\Gamma,I(\bar F)/Z_I(\bar F)) \longrightarrow
H^1(\Gamma,I(B)/Z_I(\bar F)),\qquad
B=\bar F\otimes_F\mathbb A_F,\quad \Gamma=\operatorname{Gal}(\bar F/F).
$$
In §6.2 the group $I$ here is the centralizer $I_1$ in the simply
connected cover.

`diagonalCentre` takes the intersection of the diagonal image of
$I(\bar F)$ with the centre of $I(B)$. This description uses only the
point groups. For a connected reductive group it gives the diagonal
geometric centre. Indeed the diagonal is injective, so any point of the
intersection comes from a central geometric point. Conversely the
conjugation morphism of a central geometric point agrees with the
identity on all $\bar F$-points and hence everywhere by reducedness,
separatedness and density over $\bar F$. It therefore fixes the
$B$-points. For a commutative group the entire diagonal is divided out,
as in the torus quotient of §2.1.

`AdelicCentreQuotient` is the quotient of $I(B)$ by this central
subgroup. The Galois action conjugates the first tensor factor and
preserves the diagonal and the centre. `diagonalImage` is the image of
the diagonal in this quotient. `diagonalH1` applies its inclusion to
locally constant left cocycles and passes to their cohomology classes.
The claim about the kernel of the obstruction map in Theorem 2.2 is
separate from this construction.
