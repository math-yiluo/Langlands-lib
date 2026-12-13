# Trace densities after translation off a wall and back

`HasCartanRoundTripData` packages the finite hypotheses of
`localRegularTraceDensity_roundTrip` for a Cartan at a group element $g$.
The two central characters $ξ,ζ$ are represented by parameters
$Λ_0,Λ_1$ on this Cartan. The stabilizer of $Λ_0$ has order $n$ and the
orbit map at $Λ_1$ is injective. For each Weyl element $w$, a unique
weight index shifts $wΛ_1$ into the orbit of $Λ_0$, reaching $wΛ_0$.
The traces of $D,F$ on the slice through $g$ have exponential sums
with opposite weights $-μ_i,μ_i$ and coefficients $c_i,d_i$. The product
$c_i d_i$ must be one for each index realizing such a shift.

`exists_localRegularTraceDensity_roundTrip` assumes that these data exist
on the fixed Lie algebra of every regular element with common $n$ and
index type. The group is connected and of inner type with full zero group
and trivial Lie split component. The initial admissible Hilbert
representation $π$ has finitely generated Harish-Chandra module, a
compact multiplicity bound and scalar infinitesimal character $ξ$.
Let $δ$ be an admissible Hilbert tensoring image using $D$ and $ζ$, and
$σ$ the next one using $F$ and $ξ$. For the given slice measure and split
character there are local regular trace densities for all three such that

$$Θ_σ(g)=nΘ_π(g)$$

at every regular $g$. This conclusion concerns the regular set only.

The proof uses `exists_localRegularTraceDensity_with_centralGerms` to
produce the starting density with its eigenfunction germs. Two applications
of the density construction from `LocalTraceTranslation` with empty
comparison families give the other densities independently of $g$. The
first derivative formula supplies smooth germs for the second application.
At each regular $g$, inner type makes the fixed algebra a Cartan. Choose
a real regular direction and weight bases and apply
`localRegularTraceDensity_roundTrip` to these same densities, identifying
the filtered Weyl group cardinality with the stabilizer order.
