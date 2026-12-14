# Regular frames for geometric Tate modules

Let $B$ be an abelian variety of dimension $g$ over an algebraically closed field, with $\ell$ invertible. Let $D$ be a central simple algebra over $K$, and let $i:F\to D$ be a field embedding over $K$. A `RationalTateBimoduleFrame` identifies $D\otimes_{\mathbf Q}\mathbf Q_\ell$ with the rational Tate module at the identity point. The given rational actions of $D$ and $F$ on the variety correspond to left multiplication and right multiplication through $i$ respectively.

`nonempty` assumes commuting actions agreeing on $K$, rational dimension $2g$ for $D$, and commutativity of the centralizer of $i(F)$ after scalar extension. The geometric rank theorem supplies the dimension count. The joint action is faithful by simplicity and stays faithful after scalar extension by flatness and injectivity of the extended Tate homomorphism map. The regular comparison theorem in `CentralSimpleRegularComparison` now constructs the frame. Taking $D=K=F$ gives `field` for any field action of full degree.

This is a linear algebra consequence of the Tate module results, used to compare a full-degree field action with a summand of a larger abelian variety.
