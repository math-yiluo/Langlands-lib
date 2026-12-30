# Localization of matrix cocycles

Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 37–38, uses a locally trivial central cocycle in constructing the ambient datum. This module relates the localization kernel in continuous cohomology to the matrix condition in `GaloisEllipticDatum`. It uses the dual model of the connected reductive group and the embedding of a specified maximal torus.

`asMatrix` evaluates a continuous degree-one cocycle of the dual centre in the matrix group. Its values are locally constant. Conjugation by any lift gives the prescribed action on the centre, so the additive crossed homomorphism identity gives `IsCocycle`. Conversely a **locally constant** matrix cocycle satisfying `IsCocycle` lifts by the inverse on the image of `centreMatrix`. Injectivity proves the crossed homomorphism identity after it has been verified in the matrix group.

For a continuous group homomorphism $\varphi$ into the Galois group, `local_iff` rewrites the vanishing of the pulled-back class as
$$z(\varphi(\tau))=\varphi(\tau)b-b.$$
Writing $B$ for the matrix of $b$ and $c$ for `asMatrix`, this is $B c(\varphi(\tau))x=x B$ for every lift $x$ over $\varphi(\tau)$. In the converse direction lift the central matrix $B$ to a character, choose one such $x$ by the dual model, and use injectivity. Finally `asMatrix_local` applies the equivalence to the standard decomposition homomorphisms at finite and real places, precisely the factors in `mem_absoluteSha`.
