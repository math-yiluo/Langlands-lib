# Invariance and sign of the opposite determinant character

The compact product estimate uses a character of a Levi \(M\) whose
restriction to a maximal split torus \(t:S\to M\) is the sum of the
negative weights of the Lie algebra of a larger group \(H\), with
multiplicities. Here the action on that Lie algebra is given by
\(s:S\to H\), and negativity is measured against a cocharacter \(\xi\)
of \(S\). The weight sum in Lean is `positiveWeightCharacter s (-ξ)`.
The results in `WallDeterminant` give two tests for using this character
on a real apartment fixed by a twist.

## Invariance

`positiveWeight_fixed` treats the positive sum for any cocharacter.
Let an automorphism of \(S\) fix that cocharacter and intertwine \(s\)
with an automorphism of \(H\). Transport of characters preserves the
pairing with the cocharacter. Transport of the corresponding weight
spaces is a linear equivalence, so the multiplicities agree. Reindexing
the sum by character transport cancels the pullback on each summand.

For `fixed`, suppose \(M\) is connected reductive and an automorphism of
\(M\), followed by an inner automorphism by a rational point of \(M\),
induces this same torus automorphism along \(t\). A rational character
restricting to the negative weight sum is fixed by the original
automorphism. Indeed, inner automorphisms act trivially on characters,
and equality of characters can be tested after restriction to \(t\).
The preceding argument applies since fixing \(\xi\) implies fixing
\(-\xi\).

## Strict sign

`evalHom v` is `BruhatTits.Cartan.evalAt S v`, the additive map on the
character lattice given by evaluation at the real torus vector \(v\).
For a split torus and \(H\) locally of finite type, `eval_neg` assumes
that every relative root negative on \(\xi\) is nonpositive on \(v\), and
at least one is strictly negative on both. Only finitely many weights have
nonzero weight space. Applying `evalHom v` to the sum over these weights gives
nonpositive terms and a strictly negative term, since the witnessing
root has positive multiplicity. Thus the opposite determinant character
on the torus has strictly negative evaluation on \(v\).
