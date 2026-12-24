# Seminormed test families at cofinal Hecke levels

A `SliceFamily` for a Hecke stage $X$, symmetries $σ$ and threshold $V_0$ consists of a nonempty collection of seminormed complex parameter spaces $V_j$. Each comes with a finite set $S_j$ containing both $X.V$ and $V_0$, a Hecke bound $d_j$, a family of finite local tests $v_{j,p}$, and two linear maps. The maps take values in the symmetric test module and the level $S_j$ module respectively and give the same functions. Every such function satisfies $d_j$, and its adelic Haar $L^1$ norm equals the parameter seminorm.

In each space there is a set $W_j$ with dense complex span. Its images are nonzero separated tests with bound $d_j$ and finite factor `finiteWeight` for $S_j$ and $v_{j,p}$. The images of the **whole** spaces $V_j$ together span the symmetric module algebraically. Density is only required inside each parameter space.

`SliceFamilyStatement` asserts existence for every threshold in the ordinary discrete setting assuming `CompactAt` at all infinite places and `HeckeData.Covers` for the prescribed finite subgroups. The inputs are the compact, $L^1$, adelic, place, infinite, bounded and level slice assertions and the finite slice, standard model finite place product, Hecke level and restricted Hecke assertions.

This internal formulation connects `LevelSlicesStatement` with `RestrictedHeckeStatement` for the restricted Hecke comparisons of Arthur, §1.5, Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok, §2.5, Theorem 2.5.2 and (2.5.1)–(2.5.8). One can restrict the space at a fixed level and bound to the inverse image of a closed span in $L^1$, then use the joint infinite products to obtain the global spanning assertion. No trace identity is assumed in the definition.
