# Localization of centralizer cocycles

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§2.3 and
6.6, uses localization of classes in both the derived and full centralizers.
This formulation makes the maps on representatives explicit. For a field $L$
over $F$, a map $p:\mathbb A_F\to L$ of $F$-algebras and an embedding
$j:\bar F\to\bar L$, use the tensor product map sending $x\otimes a$ to
$j(x)p(a)$. The finite and real specializations use the standard choices of
geometric places. A cochain is restricted to the local Galois group along
the decomposition homomorphism and then evaluated on points by this map.

Given $a:A\to G$, the local centralizer in $A$ is defined by centralization
of the specialized adelic element in $G$. `Equivalent` records change of
cocycle by a geometric point of that centralizer. `CentralBoundary` requires a
trivializing point there, while `Boundary` allows any geometric point of $A$.

`CocycleLocalizationStatement` asserts that localizing a centralizing adelic
cocycle gives a local centralizing cocycle and that localization commutes
with pushforward. A local centralizer coboundary is trivial in the ambient
group and pushes forward to a coboundary in the full centralizer. Finally,
full centralizer coboundaries over the geometric adeles specialize to full
centralizer coboundaries. These are the representative-level maps for the
two kernels in (6.6.2) and (6.6.3).
