# The sign of consecutive Jordan blocks

`IsCuspidalChain` records the data over a single base class at the end of the reductions in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §§5.2–5.3](https://arxiv.org/abs/2410.13504v3). A bijection numbers the occurrences over this base by $j=0,\dots,t-1$. The lengths are all $2j+1$ or all $2(j+1)$. Consecutive generator values differ and in the even case the initial value is $-1$. The use of a bijection rules out repetitions and missing occurrences in the enumeration. These are combinatorial conditions. Their relation to supercuspidality relies on the representation theory in Appendix C.

Assume that the generator values square to one. For the odd chain `fiberPairs` is

$$
\sum_{j=0}^{t-1}j+\lfloor t/2\rfloor .
$$

Induction on $t$ shows this is even, since the increment from $t$ to $t+1$ is $t$ plus one when $t$ is odd and $t$ otherwise. The product over even lengths is empty. In the even case the unequal successive values are negatives of one another because their squares agree. Hence position $j$ has value $(-1)^{j+1}$ by induction. These exponents are precisely the individual contributions to `fiberPairs`, with no middle terms.

`IsCuspidalChain.sign` gives the product formula at one base. Applying `pairCount_fibers`, exponentiating the sum and regrouping the product over all occurrences gives `cuspidal_sign` for the entire family of weight strings. It identifies $(-1)^r$ with the product of the generator values over even lengths.
