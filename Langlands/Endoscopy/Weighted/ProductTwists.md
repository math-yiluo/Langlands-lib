# Products of twisted action groupoids

Take an action of $P$ on $M$ with compatible automorphisms $\sigma,\tau$, and an action of $Q$ on $N$ with compatible automorphisms $s,v$. Give $M\times N$ the coordinatewise action of $P\times Q$. The product automorphisms respect this action.

`ProductTwists.equivalence` sends two twisted objects $(x,p)$ and $(y,q)$ to $((x,y),(p,q))$, and two arrows to the arrow with paired group element. This is a functor by componentwise multiplication. Equality of the paired group elements gives equality of the two arrows. Conversely, the transporter equation for one arrow between paired objects implies the two equations for its components by projection on both points and twists. Finally each target object is recovered by pairing its two projected twisted objects. This gives full faithfulness and essential surjectivity.

## Chamber data with class twists

`TwistedOrbits` on cells $A$ with scalar $d$ consists of an action with compatible automorphisms, `MeasuredOrbits` in its twisted groupoid, and a twisting element for each class. Every representative in a class has exactly that element as twist. In particular each cell has groupoid cardinality which, multiplied by $d$, is its integrated chamber mass.

* The empty product uses the trivial group on a point with identity automorphisms. All twisted objects are equal, the sole automorphism is the identity, and the unique chamber cell has mass one.
* Restriction of heights and basing preserve the representatives and class twists, since the measured regions and densities are unchanged.
* `cycle` transports the measured representatives along `CyclicTwists.equivalence`. On each class the new twist has the original element at the first factor and identities elsewhere. The scalar is unchanged.
* `product` takes the product measured orbits and transports them along the pairing equivalence above. Thus the two class twists are paired, while the scalars multiply as in `MeasuredOrbits.product`.

These operations assemble the point and mass data of several places while retaining the twisting elements for comparison under a gluing homomorphism.
