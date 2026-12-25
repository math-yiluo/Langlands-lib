# From unramified connecting maps to the volume of the integral subgroup

`Langlands.Stabilization.Descent.tamagawaUnramified` proves
`TamagawaUnramifiedStatement` following Mœglin–Waldspurger, vol. 2,
VII.7.12(1)–(2), pp. 904–905.

For an exact pair $X\xrightarrow{g}Y\xrightarrow{d} Z$ of modules with $d$
surjective, `quotient_cokernel` first descends $d$ to $Y/g(N)$.
The kernel of this lift is the image of $\ker d$ in $Y/g(N)$. It therefore
equals the range of $X/N\to Y/g(N)$. The second lift is bijective and takes
the class of $y$ to $d(y)$.

In the long exact cohomology sequence of $A$, the connecting map from
$H^0(A_3)$ surjects onto $H^1(A_1)$ because $H^1(A_2)=0$. The preceding
map is the one used to define the integral cokernel. Applying the two lifts
identifies the cokernel with $H^1(A_1)$. Functoriality transports this group
to $H^1(B_2)$ via $e$ (`map_bijective`). Exactness for $B$ and vanishing of
$H^1(B_1)$ and $H^2(B_1)$ make $H^1(B_2)\to H^1(C)$ bijective
(`component_bijective`). Composition gives the asserted formula on
representatives.

`ProfiniteCohomology.card_cohomology_one_eq_card_invariants` gives the
cardinality $n=|C^\Gamma|$. This is positive since the invariant module is
finite and contains zero. `injection_volume` counts the $n$ points in the
injective image and uses `MeasureTheory.sum_measure_singleton` to sum their
masses $1/n$.
