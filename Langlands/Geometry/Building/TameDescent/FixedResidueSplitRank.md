# Split rank of fixed groups under a smooth residue map with unipotent kernel

`FixedResidueSplitRankStatement` has the following hypotheses.

- The base \(R\) is a Noetherian Henselian local domain with fraction field
  \(K\) and algebraically closed residue field \(\kappa\).
- \(H\) is an affine group over \(K\), locally of finite type, with an
  action \(\theta\) of a finite group \(\Theta\) whose order is a unit in
  \(R\).
- \(c : C \to H\) represents the \(\Theta\)-fixed functor of \(H\).
- \(j : G \to C\) is an open immersion and \(G\) is connected reductive.
- \(M\) is a smooth `IntegralModel` of \(H\): an affine flat finite-type
  group over \(R\) with a specified isomorphism of its generic fibre with
  \(H\). An action \(\theta_M\) of \(\Theta\) on \(M\) is compatible with
  \(\theta\) through this isomorphism.
- \(Q\) is a smooth affine group over \(\kappa\) with an action of
  \(\Theta\). The map \(q\) from the special fibre of \(M\) to \(Q\) is a
  smooth equivariant homomorphism with unipotent kernel.
- \(d : D \to Q\) represents the \(\Theta\)-fixed functor of \(Q\).

The conclusion is \(\operatorname{splitRank} D \le
\operatorname{splitRank} G\). The proposition does not require the
valuation to be discrete, \(Q\) to be reductive or \(q\) to be surjective.
In the Bruhat–Tits application, \(R\) is a Henselian discrete valuation
ring, \(M\) is a \(\Theta\)-stable Bruhat–Tits model and \(q\) is the
quotient map from its special fibre to the maximal reductive quotient.

The proof constructs a closed fixed representative of the integral model
and shows that it is smooth. Formation of its fixed functor commutes with
the fibre base changes. The induced map on fixed residue groups is smooth
with unipotent kernel. By `SmoothUnipotentTorusLiftStatement`, every split
torus in the fixed residue group of \(Q\) lifts to a split torus of the
fixed special fibre. Henselian split-rank specialization,
`splitRank_residue_le`, bounds the split rank of the fixed special fibre
by that of the fixed generic fibre. Each generic split torus then factors
through the connected reductive open subgroup of the generic fixed group.
Taking suprema of the ranks of the split tori gives the comparison.

The inequality is a derived comparison. Its setting is that of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §12.2.3(1),
printed p. 440. There the fixed functor of a \(\Theta\)-stable integral
model is represented by a closed smooth subgroup with generic fibre
\(H^\Theta\), whose generic identity component is the group \(G\).
Kaletha–Prasad Proposition 12.2.4 and Lemma 12.2.5, printed pp. 441–442,
lift a \(\Theta\)-stable torus of the maximal reductive quotient through
the smooth connected unipotent radical. Prasad–Yu, *On finite group
actions on reductive groups and buildings*, Proposition 1.1, printed
pp. 547–549, constructs a stable torus with coprime cohomology on
successive congruence quotients. The proof here does not use a stable
torus. It lifts split tori of the fixed residue group through the smooth
map of fixed groups and compares ranks by Henselian specialization.
