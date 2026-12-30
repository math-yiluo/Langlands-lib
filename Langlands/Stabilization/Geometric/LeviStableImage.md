# Images of regular stable classes under a Levi embedding

Arthur, *A stable trace formula I. General expansions*, §1, pp. 16–22,
uses ordinary orbital distributions in (1.4), sums over the ordinary classes
in a strongly regular stable class in (1.6), and induction in (1.7).
`LeviStableImageStatement` isolates a geometric fact for comparing these
sums on lifts. It is derived from the frame and central torus conditions in
the multiple group model.

Let $m:M\to G$ be a global Levi embedding over a number field, with a
comparison of the central tori $W$ in $M$ and $Z$ in $G$. Let $V$ be a
finite set of places containing the archimedean places.
`GlobalLeviEmbedding.pointImage` applies the local map on each component
of a tuple, including the local index map. The statement has three parts.

* On a tuple indexed by a global component $i$ this gives the tuple on
  $m(i)$ supplied by `componentMap`, including the reindexing at each place.
* Two tuples related by geometric conjugacy up to rational local central
  translations have images related in the same sense.
* Take a regular stable class $\delta$ of $M$ and one $\epsilon$ of $G$,
  each for its own central character. Suppose one lift in one ordinary orbit
  of $\delta$ maps to a lift in an orbit of $\epsilon$. There is a unique map
  $\phi$ from the ordinary orbits of $\delta$ to those of $\epsilon$ such
  that the image of **every** lift of $b$ belongs to $\phi(b)$.

The last part requires no character matching. The given image in
$\epsilon$ forces triviality of the rational central stabilizers of all the
other images, so they satisfy the target character condition. This is a
statement about images of points. It gives no assertion of bijectivity,
measure normalization or existence of an ambient regular class for a
specified $\delta$.
