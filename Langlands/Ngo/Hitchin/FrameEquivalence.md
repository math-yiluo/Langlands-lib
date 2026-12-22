# A single orbit classified by relative frames

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, p. 84,
compares pairs over the regular semisimple open with the reference pair.
This module gives a criterion for the classification by stabilizer torsors
on that open, formulated for quotient objects over a general scheme.

Let $G$ act on $Z$ and fix $P$ in the groupoid of pairs $[Z/G](S)$.
Assume $G$ and $H$ are affine group schemes and $H$ is flat and locally
of finite presentation. `RegularAction.frameEquivalence` gives

$$
[Z/G](S) \simeq \operatorname{Tors}_{\mathrm{fppf}}(S,H)
$$

provided $P$ has a commuting $H$-action preserving its field and simply
transitive on each fibre of the field on all tests, and for each $Q$
there are points of both bundles with the same field fppf locally on $S$.
The equivalence does not require a trivialization of the bundle of $P$.

Choose `FrameModel` for each $Q$ by sheaf torsor representability.
Postcomposing evaluations defines the map of relative frames induced by an
arrow of pairs. Uniqueness gives the functor laws. Faithfulness follows by
checking maps on representatives of the twist. For fullness, use a given
map of frame torsors to compare the two twists and use the field formula
to obtain an arrow of pairs. Its action on frames is the given map by
uniqueness. For essential surjectivity, twist $P$ by any $H$-torsor.
The field descends along the twist, and the quotient map gives an
isomorphism from that torsor to the resulting frame torsor. The identity
map of $P$ also defines a section `FrameModel.identityFrame` over $S$.
