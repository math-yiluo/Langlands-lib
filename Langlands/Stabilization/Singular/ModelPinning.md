# A rational chamber and model torus at hyperspecial level

`ModelPinningStatement` is a construction for the choice of torus and
hyperspecial subgroup in Kottwitz, *Stable trace formula: elliptic singular
terms* (1986), proof of Proposition 7.5, p. 389, immediately after (7.5.3).
The description by a relative centralizer and a rational chamber is derived.

Let $F$ be a nonarchimedean local field with its valuation and topology,
$G$ a connected reductive $F$-group and $N$ an integral model over
$\mathcal O_F$ whose group scheme is reductive. There is a closed split
torus $S\hookrightarrow N$ whose generic and special fibres are maximal
split tori of the respective fibres. There is also pinning data for $G$
over $\overline F$ with the following properties.

* The ordinary Galois action preserves the chosen chamber, so it is the
  star action on the root datum.
* The inclusion of $S_F$ in $G$ factors through the pinning torus. The
  latter represents the full centralizer of $S_F$.
* The pinning torus comes from a closed relative torus of $N$ with generic
  identification respecting the inclusions (`LiePinnedModel`). This integral
  inclusion itself represents the centralizer of $S$ on all tests.

The last property makes the integral and generic tori refer to the same
embedding, as required for the integral position argument.
