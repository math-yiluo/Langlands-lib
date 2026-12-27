# Vanishing for a nontrivial character on the fixed center

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.1, p. 184, assumes a unitary ambient character. Waldspurger, *La formule
des traces locale tordue*, arXiv:1205.1100v2, §2.5 p. 36, assumes in addition
that the character is trivial on the fixed center. `CentralVanishingStatement`
states the supplementary argument for the map of MW II.1.6. The field is
nonarchimedean of characteristic zero and the Levi is specified by `SourceLevi`.

The restriction of the ambient character is unitary. Its triviality on
the fixed Levi center implies triviality on the fixed ambient center.
Indeed the ambient center belongs to the Levi, and the inner conjugation
introduced by the Levi origin acts trivially on that center.

## The complementary case

Suppose now that the restriction to the fixed Levi center is nontrivial.
Choose $z$ central and fixed by the Levi twist, with $\omega(z)\ne1$.
The compact and almost compact Levi orbital quotients are subsingletons.
The ordinary trace of every `TemperedOmega` representation vanishes, as do
all its imaginary twists in any full lattice coordinates. In particular
the virtual trace span is zero.

For every such inducing representation the normalized induced action exists
and its twisted distribution vanishes at every parameter. For each rational
chamber system there is also an induced action in its base compact picture
and a unique weight on it. Every such weight has `WeightLaws`, including
the regular chamber limit on each open fixed space. The trace after
multiplying the integrated action by the weight is zero for every choice
of the normalized action. Thus `IsWeightedFamily` holds precisely for the
zero family. These assertions concern traces and do not say that the weight
operator is zero.

## Mathematical origin

Central conjugation by $z$ fixes each twisted Levi point. For the orbital
forms, a nontrivial character on the neutral centralizer already gives zero
by the orbital convention. When the character descends to the quotient
used in integration, translation by $z$ preserves the measure and multiplies
the integrand by $\omega(z)$. Again the result vanishes. Vanishing on the
almost compact tests follows by cutting at the orbit height.

The covariance in §2.5 gives $\pi(z)A\pi(z)^{-1}=\omega(z)A$. Conjugation
by $\pi(z)$ commutes with the ordinary group action and leaves the phase
factors unchanged. In normalized induction, apply the same automorphism
pointwise to the values of a section. It preserves ordinary covariance
and the section restriction to the compact picture, commutes with right
translation and multiplies the twisted operator by $\omega(z)$ under
conjugation. The construction of the induced action uses the character
restriction and its triviality on the radical, both supplied by the Levi
data. It uses no triviality on the fixed center.

The standard integrals intertwine this pointwise operation between the
section spaces. Continuation and passage to the regular value on each
finite fixed space preserve the intertwining relation, as in the
functoriality argument of §2.7 (1)–(3). The weight is constructed from
these underlying ordinary blocks just as for an admissible character.
Invariance of finite-rank trace under conjugation now forces the ordinary,
induced and weighted traces to vanish. This is a derived statement of the
central argument outside the character convention of §2.5.
