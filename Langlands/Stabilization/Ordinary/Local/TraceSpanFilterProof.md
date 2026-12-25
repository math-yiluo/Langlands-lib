# Proof of localization of regular spans

`traceSpanFilter` uses the stable cutoffs of `traceStableRows`. Inside a given neighborhood $U$ take a smaller neighborhood $W$ such that every row lies entirely inside or entirely outside $W$ according to its index. Each ordinary evaluation belongs to the distributions supported on its parameter fiber, by the definition using vanishing tests. Thus the stable span indexed inside $W$ is supported in $U$.

Conversely, let $\delta$ be in the span indexed by $R$ and supported on the interior of $W$. For each test $f$ choose a test $b(f)$ agreeing with it over $W$ and vanishing outside. Induction on membership in the span constructs a distribution in the span indexed over $W$ within $R$ that sends $f$ to $\delta(b(f))$. On a single row keep the row or replace it by zero, then add and scale these choices. The choice of test need not be linear. The difference $b(f)-f$ vanishes near every parameter in the interior, so its pairing with $\delta$ is zero. The constructed distribution is therefore $\delta$.

These two inclusions give equality of filters. For the ordinary span use rows consisting of a single coefficient one at their own index. The same neighborhoods and test cutoffs work for these rows.
