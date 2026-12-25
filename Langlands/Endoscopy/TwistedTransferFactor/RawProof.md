# Recovering the factor on matches

The theorem `raw` proves [RawStatement](Raw.md). The argument applies to either corrected sign convention. It uses [absolute](AbsoluteProof.md) for the quotient equations without the discriminant.

## Support and restriction

Both square roots in the discriminant quotient are nonzero by regularity. For the source, `delta_ne` uses reductivity and finite geometric outer order. For the denominator it uses the auxiliary group's discriminant lemma. The zero extension in `coefficient` therefore has support exactly the matching locus, since the other two factors are units. At a match $x$, `on_locus` gives the value $e b(x)d(x)$ with $d$ the discriminant quotient. Two functions with that support agree everywhere once they agree there (`raw_ext`).

## Inverse construction

In `raw_coeff` the common scalar $e$ cancels from a quotient at two matches. The discriminant comparison in `absolute` gives precisely the remaining quotient equation for $b$. Conversely, given a raw factor $\Delta$, `raw_equiv` restricts it to the matching locus and divides by $d(x)$ in $\mathbb C^\times$. The support condition justifies passing to units, and multiplication by $d(x)$ recovers $\Delta$ on matches. Extension by zero recovers it everywhere. Cancellation of $d(x)$ proves uniqueness for $e=1$.

## Existence and a prescribed value

This correspondence transports the existence criterion from `absolute`, namely transitivity of the relative third term. When a match $o$ exists, `raw_scalar` applies the classification by a common scalar to the factor based at $o$. Evaluating at $o$, `raw_prescribe` chooses $e=c/(b(o)d(o))$ to obtain a specified nonzero value $c$, and the same equality forces uniqueness. If there are no matches the zero function has the required support, the quotient condition is vacuous, and `raw_ext` gives uniqueness.
