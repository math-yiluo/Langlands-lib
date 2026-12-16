# Selection on a finite-length product representation

This is the character calculation behind selection on the Levi in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, [Appendices C.2–C.3](https://arxiv.org/abs/2410.13504v3). Let $H$ and $K$ be Hausdorff locally compact totally disconnected groups. Take the product automorphism $\alpha\times\beta$ and an irreducible admissible outer type $\tau$ with an involutive extension $A$ over $\alpha$. The intended application groups the two outer blocks into $H$.

`TwistedExtension.Fixed.model` uses `admissibleProductFactorization` on a fixed irreducible step $x$ of a series. This produces two admissible irreducible factors $\sigma,\pi$ and an ordinary equivalence $\sigma\boxtimes\pi\simeq x$. `Fixed.piece` keeps the entire representation and its actual twisting operator on the original carrier. The chosen factors describe that representation without prescribing separate twisting operators.

`Selection.ofFixed` indexes the pieces by the positions in the fixed list. For an admissible smooth representation $B$ with involutive extension $T$ and a series with fixed list $f$, `Selector.apply_series` proves

$$L(\Theta_{B,T})=\sum_{i<|f|}\Theta_{\operatorname{Hom}_H(\tau,f_i),\,F\mapsto T_i F A^{-1}}.$$

Here $L$ is any selector with the given measures. The formula follows by applying `Selector.apply_sum` to `Series.twisted`. In particular it uses the multiplicity spaces on irreducible subquotients. No exactness of the multiplicity space functor on $B$ is required.

`Selector.eq_of_finiteLength` constructs a common series using `exists_series`, proving independence of the chosen selector on such inputs. `Selector.series_congr` gives equality of the selected sums for series with equal original twisted distributions, including different series on the same representation. Existence of a selector for a continuous product involution is provided by `Selector.ofInvolution`.
