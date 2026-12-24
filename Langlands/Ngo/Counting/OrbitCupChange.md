# A specified local dual parameter under a change of separable closure

`Langlands.Ngo.Counting.OrbitCupChangeStatement` concerns a torus $T$ over a nonarchimedean local field $F$, a finite Galois splitting extension $E/F$ and two separable closures $K,K'$ with given embeddings of $E$. Assume a field isomorphism $e:K\simeq_F K'$ respecting these embeddings and a multiplicative equivalence $r$ on locally constant first cohomology transporting point cocycles by $e$ as in `CarriesOrbitCocycles`.

For each fixed dual parameter $ξ$ over $K$, there is a unique fixed dual parameter $ξ'$ over $K'$ with `SameFiniteParameter`. This means that for every cocharacter over $E$ the two parameters agree on its scalar extensions. For any such $ξ'$ the cup evaluation `HasTorusValue` for $ξ$ at a class $y$ gives $v$ exactly when evaluation for $ξ'$ at $r(y)$ gives $v$.

This internal comparison relates the field of the Lie orbit to the closure used to compute the completed Picard weight. It draws on finite splitting coordinates, the local invariant and local duality. It compares individual fixed dual points, which is needed when a parameter has already been specified in a cameral chart.
