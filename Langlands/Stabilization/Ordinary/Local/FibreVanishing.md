# Vanishing for nonidentity fibre labels

`FibreVanishingStatement` gives the torus and component group argument
on p. 124 of Arthur, *A stable trace formula III*, combining the reduction
of Corollary 7.5 (pp. 114–116) with Lemma 8.1 (pp. 118–124).

Let $E/F$ be a Galois splitting field of a torus $T$ over a number
field. Take a Galois-stable submodule $Y$ in the cocharacter lattice,
representing the coroot lattice in the application. Choose a place
$w(v)$ above every finite place $v$. With the action restricted by
its decomposition homomorphism, `LocalKappa` is the relative component
group defined in `FibreLabel`. The image of a globally fixed dual
character $\kappa$ in this group is `localLabel`. Write $D(V)$ for
`equalRankPlaces`, the subset of a finite set $V$ of finite places
where the rank of the local fixed part of $Y$ equals its global value.

Assume three distinct full places $P,Q,U$ in $V$ with compatible
identifications of the completions as in `FullCompletion`. Take a finite
family of nonzero split characters cutting out the regular locus by
$\chi_i(x)\ne1$. For each finite place and each local label, let a
complex function of the local torus point be given. For every globally
fixed $\kappa$ with nonidentity global label, write $d_v$ for the function
indexed by its local label. Require the following properties.

* On $D(V)$ the functions are continuous on the local regular loci.
  The functions at $P,Q,U$ agree via the two identifications in the
  sense of `FullCompletion.Agree`. At $P$ assume the inversion identity
  $d_P(x)+d_P(x^{-1})=0$ of (8.3).
* For each regular rational point $y$ bounded outside $V$ and the
  completely split places, there is a finite enlargement $S\supseteq V$
  with $\sum_{v\in D(S)}d_v(y_v)=0$. Boundedness requires unit values
  for all split characters at each upper place in question.
* On $D(S)\setminus V$ where the local label is nonidentity, assume
  values $B_v,C_v$ with $C_v=d_v(y_v) B_v$. When all character values
  are units at $w(v)$, require `UnitValue` for $B_v$ and $C_v=0$.
  These are the unit test inputs to `FibrePlaceSumStatement`.

Then at $P$ the function for **every** nonidentity local label vanishes
on the regular locus. Lifting such a label and isolating the three
terms in (7.13) are part of the conclusion's derivation. Only the
finite places in $D(V)$ contribute to (8.2) in this application.
The statement takes as inputs the field data, local function properties,
enlarged identity and unit test conditions. Applying it to weighted
orbital integrals also requires their identification with these data.
