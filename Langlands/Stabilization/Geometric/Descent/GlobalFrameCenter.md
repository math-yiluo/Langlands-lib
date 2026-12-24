# Localization of transported central embeddings

Arthur, *A stable trace formula I. General expansions*, §§1 and 4,
uses central data shared by the components of a global $K$-group and
compatible with localization. The inverse image of a neutral centralizer
in *A stable trace formula II. Global descent formulas*, §1, pp. 11–13,
inherits these data. This module constructs the global and local
embeddings of the torus on a given global descendant.

`Localization.center_of_one` works over any field extension in
characteristic zero. Suppose central tori of two multiple groups are
identified over the larger field. If the embeddings correspond under
localization at one index $k$, they correspond at every index $i$.
To see this, use geometric test points and choose the compatible pair of
frames from the localization. Express a central point in component $i$
using the frame from $k$ to $i$. The forgetful map on points is injective
and intertwines the two frames. After applying it, the equality at $k$
and compatibility of the original torus with its frame give the desired
equality at $i$. No restriction on the fibres of the index map is needed.

`CentralTorus.atLocalization` transports the embedding at the image of
$k$ across the local frame. `GlobalCentralTorus.ofComponent` combines
this construction at every place with transport across the global frame.
It retains the original global torus, its specified local tori and the
identifying isomorphisms. Only the embeddings change.

For a `GlobalDescendant` $E$, `E.center` applies this to the central
embedding in the component identified by $E$. The equality
`E.center_embed_comp` shows that composing this embedding with the
inclusion gives the original global kernel map.
