# The maps of Levi spaces by centralizers

`LeviCentralizerSpacesStatement` is a linear formulation of the centralizer argument of J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3 (4)–(8), (10), pp. 161–163 (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).

Let $R=\mathfrak a_{\bar R}=\mathfrak a_{M'_\epsilon}$ in the common real ambient space and let $a$ be the map into real directions of the barred adjoint dual torus with character lattice $Y_B$. For $\Phi\subset Y_B$, `centralizerSpace B a R Φ U` is
$$
 C_\Phi(U)=\{x\in R: a(x)(y)=0\text{ whenever }y\in\Phi\text{ and }a(u)(y)=0\text{ for all }u\in U\}.
$$
These equations use precisely the roots of the dual group trivial on the split directions of $U$. The centralizer keeps those roots and its central directions kill them.

`LeviCentralizerSpaces` takes the barred Levi spaces to be fixed by this operation for the full set of coroots of $B$. The epsilon spaces, in coordinates transported by the nonstandard correspondence, are fixed by the analogous operation for a subsystem depending on the lift. The data require determination of each Levi by its space, the two centralizer descriptions of the maps `forward` and `backward`, and identification after applying $a$ with real directions of the respective fixed centres defined by character equations. The subsystem is a subset of the full set. This formulation assumes the comparison of root coordinates and does not construct the nonstandard correspondence.

The conclusions include finiteness of both Levi sets, inclusion (6), equality (8) on the image of the reverse map and the section property. They also identify the barred ellipticity test with equality in (6). The map $a$ may have kernel, as happens when passing to the adjoint quotient. Every space fixed by $C_\Phi$ already contains $R\cap\ker a$.
