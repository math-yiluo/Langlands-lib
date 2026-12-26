# Chamber labels in a larger apartment

The two arrangements for the leading centralizer in `LeadingFan` motivate this construction. The chamber correspondence uses ambient labels on the image of a flat. The centralizer heights use embedded roots on a flat enlarged by the orthogonal complement of the image. The following comparison works in finite-dimensional real inner product spaces and is independent of the group realizations.

## Restriction of labels

Let $f:E\to E'$ be a linear isometry and let $R\subset E$ and $S\subset E'$ be finite. `GMFamily.rootLabels f S R` consists of the $s\in S$ such that

$$\langle s,f x\rangle=\langle r,x\rangle\quad(x\in E)$$

for some $r\in R$. This $r$ is unique, while a single $r$ can have many labels. Replacing $R$ by its positive subset at $x$ gives exactly the labels positive at $f x$ (`LabelsChambers.posSet`).

`LabelsChambers f R a S b` requires that every root in $R$ has a label, $f$ sends the subspace $a$ into $b$, and every $y\in b$ has the same pairings against the labels as some $f x$ with $x\in a$. Under these hypotheses `subset_iff` reflects inclusion when the first subset is contained in $R$. For the forward direction one picks a label for each root and uses uniqueness of its restriction.

`LabelsChambers.equiv` takes a chamber of $R$ on $a$ to the set of its labels, a chamber of `rootLabels f S R` on $b$. For regular $x$ in $a$, any label vanishing at $f x$ restricts to a root zero on all of $a$, hence vanishes on $b$ by the representation hypothesis. Conversely, representing the values at a regular $y$ gives a regular point of $a$, since every root has a label. These facts give well-definedness and surjectivity. The inclusion test gives injectivity. In particular `of_map` applies to $b=f(a)$ given just the coverage of $R$.

## Embedded roots and heights

For $S=f(R)$ the labels of any subset of $R$ are its images. In `LabelsChambers.padded` the target flat is $f(a) + f(E)^\perp$. A vector $p=f x+z$ in this flat pairs with $f r$ as $x$ pairs with $r$. This gives the required representation and the equivalence `EmbeddedChambers.equiv`, acting by `Finset.map`.

Assume now that $R$ is a root set and $a$ a Levi space for it. `EmbeddedChambers.positive` transports a positive orthogonal set on the chambers of $R$ to any family on the enlarged flat whose chamber values are the embedded values. By `SupportsChambers.of_positive` the original vertices maximize pairing with a direction on chambers containing its positive roots. The decomposition of $p$ above preserves both the positive-root condition and the pairing with each vertex. Thus the transported family also satisfies `SupportsChambers`, which implies positivity by `SupportsChambers.positive`.
