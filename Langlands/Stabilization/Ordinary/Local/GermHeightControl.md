# A single height component near a germ centre

`GermHeightControlStatement` gives uniform height control for a row on the almost compact orbital quotient over a nonarchimedean local field of characteristic zero. Let $L$ embed the Levi space $M$ into $X$, and let $D$ describe the centre in the parameter space of $M$. Suppose the source height is $a$ on the inverse image of a neighbourhood of $D.c$ (`GermHeightNeighbourhood`). This is an explicit hypothesis on the topology of the parameter space. Local constancy on the group alone would not justify it.

Let $T$ be linear from geometric distributions on $M$ to linear forms on the almost compact orbital quotient of $X$. Each $T(x)$ must depend on finitely many height components, which may vary with $x$. The second assumption, `CompactHeightAction`, concerns compact tests. If $x$ is carried by $R$ in finitely many orbits and $b$ of the embedded height has constant value $c$ on the closure of $R$, multiplying the test by $b$ of the target height multiplies its evaluation by $c$.

Then eventually in the filter `nearClasses` at $D.c$, for every geometric input $x$, the whole functional $T(x)$ equals its restriction to compact classes composed with extraction of the **one** component at `leviHeight L.L a`. This gives the singleton controlling set for each lower row in `CompactLowerGermsStatement`, also on restricting to equisingular support.

## Origin

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.6–7, pp. 197–198, describe the almost compact extension and the height multiplier formula (1) for point integrals and compactly supported multipliers. The hypothesis here uses the geometric distribution version with arbitrary height functions as in `TwistedGeometricStatement`. Only the indicator of a single height is used. The uniform conclusion for the filter of classes is a derived localization result. It neither constructs the invariant weighted rows nor assumes support of such rows on the conjugacy class.
