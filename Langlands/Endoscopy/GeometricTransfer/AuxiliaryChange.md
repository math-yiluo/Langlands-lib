# Auxiliary changes on geometric distributions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.5–7 (pp. 35–41) and I.5.6 (p. 133) use the multiplier on corresponding
lifts to change auxiliary data. `AuxiliaryChange` combines a
[transition on tests](../SimultaneousTransfer/Transition.md) with its
downstairs chart identification and the [alignment of orbital
data](../SimultaneousTransfer/TransitionOrbit.md).

## Support

The downstairs homeomorphism $b$ sends twisted conjugation by $g$ to twisted
conjugation by the corresponding group element. Therefore finite rational
orbit covers transport in both directions. For sets $\mathcal O,\mathcal N$
consisting of twisted semisimple points with $b^{-1}\mathcal N=\mathcal O$,
`over_preimage` proves that the same preimage identity holds for
[points over those sets](SemisimpleSupport.md).
Indeed the group isomorphism carries centralizer elements to centralizer
elements and commutes with the left action via $b$. A group morphism
preserves unipotence by restriction of each matrix representation. Applying
this to the isomorphism and its inverse transports the commuting unipotents.

## Quotients and duals

`quotient` uses the descent laws to identify the stable orbital quotients.
On tests its value at a lift $q$ is the value at a corresponding lift $p$
multiplied by the transition weight $w(p,q)$. Thus vanishing of the original
test over $b^{-1}N$ implies vanishing of its image over $N$. Applying the
same argument to the inverse change gives `distributions`, an equivalence
on stable geometric distributions, and `supported`, its version over the
two semisimple sets. These maps go from the second dual space to the first.

If two multipliers on the same corresponding pairs differ by a constant
factor $a$, `scalar` gives multiplication by $a$ on the quotient change.
`distributions_scalar` gives the same factor on its transpose by complex
linearity. This uses pullback of forms.

## Compatibility with transfer

`quotient_transfer` uses the [row comparison under normalized
transitions](../SimultaneousTransfer/TransitionRows.md) and restriction of
matching maps to show $b_* L=R$ for the two test transfers.
`transfer_independent` then gives $L^* b_*^*\delta=R^*\delta$ on the
specified supported space. These formulas use the Haar coordinates
identified by the alignment hypothesis. They require the transition and
its normalization relative to the two sets of transfer factors.
