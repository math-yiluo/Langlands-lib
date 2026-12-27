# Scalar test for the kernel relation

`OrbitTransportLaws` is a derived criterion for the passage to geometric distributions in Mœglin–Waldspurger, volume 1, II.1.5, p. 196. In the notation of `OrbitTransport`, every pair $p,x$ admits a positive transport ratio $c$. For every such ratio the ordinary generator at $x^{-1}p\alpha(x)$ equals the generator at $p$ multiplied by the nonzero `factor P p x c`. This includes singular points and allows arbitrary normalizations of their neutral centralizer measures subject to `PointMeasures`.

For each row $g$, preservation of all finite relations among the ordinary generators is equivalent to the conjunction of the following two conditions.

* The weighted form vanishes whenever the ordinary generator is zero.
* For each $p,x,c$ satisfying the transport condition, the weighted form transforms by `factor P p x c`.

These are conditions on the weighted forms. The ordinary transformation law and existence of a ratio have no analogous hypotheses. The separate spanning assertion in `PointMeasures.Presentation` lies outside this criterion.
