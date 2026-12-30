# Arthur's normalization on other realizations of the standard module

Let $W$ be a representation of $\mathrm{GL}_n(E)$ with an operator `act` carrying
Arthur's normalization `r : ArthurNormalized σ hσ ψ W act`
([`MixedOperators`](MixedOperators.md), AGIKMS §1.4). Then $W$ is the Langlands quotient
of the standard module `r.model`, an induction of irreducible tempered blocks with
strictly decreasing real exponents. The operator `act` descends from the
Whittaker-normalized twist `r.op` of `r.model` through the Langlands projection
`r.proj`. This module transfers this description to other realizations of the standard
module and to other quotient maps.

## Results

- `nonempty_equiv_standardModule`: for every tempered Langlands datum $e$ whose
  Langlands quotient is $W$, the model `r.model` is isomorphic to the standard module of
  $e$. The data of `r` form a tempered Langlands datum $d_0$, whose standard module is
  `r.model` by `twistedProductInduced_eq_induced_real`. After the universe lift $d$ of
  $d_0$, both $d$ and $e$ have Langlands quotient $W$. The uniqueness of Langlands data
  `glRegularLanglandsDataUniqueness` matches the two data, and
  `nonempty_standardModule_iso_of_matching` turns the matching into an isomorphism of
  standard modules.
- `exists_lift`: let $\Psi$ be an isomorphism of `r.model` with a representation $Z$,
  $q: Z\to J$ an intertwining map and $\varphi: J\cong W$. Then
  $a = \Psi\circ \mathrm{op}\circ\Psi^{-1}$ is a $\theta$-twisted automorphism of $Z$. It
  fixes the nonzero Whittaker functional $\Omega\circ\Psi^{-1}$, where $\Omega$ is
  `r.functional`, and $\varphi(q(a x)) = \mathrm{act}(\varphi(q x))$. The last identity is
  `ArthurNormalized.descends` applied to the map $\varphi\circ q\circ\Psi$ from the model
  to $W$.
- `eq_of_isArthurDescent`: let $\Theta: I\cong$ `r.model`, $\kappa: Y\cong W$, and let $A$
  be an automorphism of $Y$ which is Arthur's descent
  ([`TwistedGL.IsArthurDescent`](../TwistedGL/StandardDescent.md)) for every
  Whittaker-normalized twist of $I$. Then $\kappa(A y) = \mathrm{act}(\kappa y)$ for all
  $y$. The proof applies the hypothesis to the twist $\Theta^{-1}\circ\mathrm{op}\circ\Theta$,
  normalized by $\Omega\circ\Theta$. It uses the descent equation for the map
  $s = \kappa^{-1}\circ$ `r.proj` $\circ\,\Theta$ from $I$ to $Y$. Given $y$, choose $m$ with
  `r.proj` $m = \kappa y$; this is possible because the projection is surjective. Then
  $A y = A(s(\Theta^{-1} m)) = s(\Theta^{-1}(\mathrm{op}\, m))$. Applying $\kappa$ and the
  defining identity `r.induces` gives $\mathrm{act}(\kappa y)$.
