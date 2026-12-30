# Rank-one cuspidal blocks for auxiliary characters

`LateRankOneStatement` concerns a number field $K$ with compact additive adelic quotient.
For a field automorphism $c$ and a finite-order Hecke character $\chi$ with
$\chi\circ c=\chi^{-1}$ on idele classes, the statement assigns a class in
`GlobalPacket.FixedClass c 1`. Thus its whole operator class is unitarizable and
the cuspidal class is contragredient to its arithmetic pullback. For the identity
automorphism the statement explicitly includes every $\chi$ with $\chi^2=1$.

`Late.RankOneLifts` requires an injective assignment on the indicated set of
characters. Each class has an actual cuspidal representative with central character
$\chi$ and a spectral presentation. At **every** finite place $v$, a complex
linear identification of its local factor with $\mathbb C$ carries the action
of $g$ to multiplication by $\chi_v(\det g)$.

This is a derived rank-one ingredient for Arthur, *The Endoscopic Classification
of Representations*, Proposition 7.2.1, pp. 397–399, especially (7.2.6), and the
conjugate-dual setting of Mok, *Endoscopic classification of representations of
quasi-split unitary groups*, Proposition 8.3.1, pp. 236–238. For degree one the
determinant character is itself the desired block. Twisting the constant cusp
line gives an actual representation, and the inverse relation makes multiplication
of scalar coordinates an invariant pairing with its pullback. Central characters
distinguish the resulting classes. The assertion assumes the global characters
as inputs. It makes no prescription of their values, no assertion for infinite-order
characters and no choice of a unitary embedding sign.
