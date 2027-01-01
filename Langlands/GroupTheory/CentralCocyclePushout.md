# Changing coefficients in a central cocycle

For a normalized central two-cocycle $\sigma$ on a group $G$ with abelian coefficients $A$, let $E_\sigma$ denote its extension. For a homomorphism $f:A\to B$ to another abelian group, the coordinate map

$$ E_\sigma\longrightarrow E_{f\circ\sigma},\qquad (a,g)\longmapsto(f(a),g) $$

realizes change of coefficients by a central pushout. This algebraic identification allows one to use cocycle coordinates for pushouts such as the one by the Weil index in Fintzen–Kaletha, arXiv:2611.31396v1, Lemma A.8.6(2), p. 93. The argument derives from the multiplication in `NormalizedTwoCocycle.Extension` and the quotient in `GroupTheory.ExtensionCentralPushout`. It requires no surjectivity of $f$ or topology.

The construction uses `CentralTwoCocycle.groupExtension` from `Langlands.Covering.KazhdanPatterson.PushoutComparison` for the inclusion and projection with their exactness proofs. `changeCoefficients` implements the coordinate map by the constant-one cochain. To verify the universal property in these coordinates, take homomorphisms $u:B\to H$ and $v:E_\sigma\to H$ into any group with commuting images and $u(f(a))=v(a,1)$. Then `liftMap` sends

$$ (b,g)\longmapsto u(b)v(1,g). $$

The section product contributes $v(\sigma(g,h),1)$, which equals $u(f(\sigma(g,h)))$ by agreement. Commuting the images proves multiplicativity. The map restricts to $u$ and $v$ on the two inputs. The factorization of $(b,g)$ into the new kernel element and the image of the old section proves uniqueness.

In particular the two canonical maps into

$$ (B\times E_\sigma)/\{(f(a)^{-1},(a,1)):a\in A\} $$

induce `mapEquivPushout` from $E_{f\circ\sigma}$ to that quotient. The lift fixes the included $B$ and preserves projection to $G$, so `mulEquivOfGroupExtension` gives bijectivity. The three comparison lemmas record the inclusion, old extension map and projection under the resulting equivalence.
