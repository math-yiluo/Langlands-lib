# Detecting global functions on a marked fibre

Let $X$ be connected and proper over a field, $q : Y \to X$ proper and flat
with $Y$ reduced, and $z : Z \to X$ any map from a nonempty scheme.
`MarkedCover.embedding` embeds $\Gamma(Y,\mathcal O_Y)$ into
$\Gamma(Y\times_X Z,\mathcal O)$ by restriction along the first projection.
In particular one can use a single marked point, even when $Y$ has several
connected components.

The proof of `MarkedCover.injective` takes the difference $f$ of two
functions agreeing on the pullback. Properness over the field makes the
algebra of global functions finite dimensional. Its spectrum is discrete,
so pulling a basic open back to $Y$ gives a clopen set $D(f)$. The map $q$
is closed by properness and open by flatness and local finite presentation
(the base is locally Noetherian). Hence a nonempty $D(f)$ would map onto
$X$. A point above the image of any point of $Z$ would then lift to the
pullback, contradicting the vanishing of $f$ there. Thus $D(f)$ is empty,
and reducedness gives $f=0$.

This is an auxiliary argument for rigidification as in Ngô, *Le lemme
fondamental pour les algèbres de Lie* (2010), §4.5.6 and Proposition 4.5.7,
pp. 62–63. The application is to coordinates of maps from the split cameral
cover to an affine torus. The embedding addresses uniqueness over the field.
Representability of the framed Picard functor is a separate question.
