# Comparing two corrected pullbacks of a first Chern cocycle

Let \(I\subset R\) be an ideal with \(I^2=0\). Let \(L_1\) and \(L_2\) be local
pullback systems (`LocalPullbacks`) from a finite affine cover \(U\) of \(X\) to
a cover \(V\) of \(Y\), possibly with different chart assignments
\(\beta_1,\beta_2\). Let \(\mathcal L\) be a line bundle on \(Y\) with frames
\(e\) on \(V\), with transition units \(T_{ab}\) (the frame at the second vertex
is \(T_{ab}\) times the frame at the first). For a tuple \(\tau\) of charts of
\(U\), write \(P^{(k)}_{\tau}(i;a,b)\) for the transition unit of the
\(\beta_k\)-charts on the edge \((a,b)\), pulled back by the local lift of
\(L_k\) at the vertex \(i\) (`pulledTransition`).

Suppose given units \(w_j\) on the charts of \(U\) (`chartUnitAt` restricts them
to tuple intersections). `CongruentPullbackPair` asks that on every pair
\(\tau=(\tau_0,\tau_1)\),
\[ P^{(2)}_\tau(0;0,1)\equiv w_{\tau_0}^{-1}P^{(1)}_\tau(0;0,1)w_{\tau_1}
\pmod{I} \]
(`twistedTransition`). This is what happens when the reductions of the two
pulled-back line bundles are isomorphic, with \(w_j\) lifting the ratio of the
two induced frames on the reduction.

- `cochainTwo_firstChern_sub_of_congruentPair`: under this hypothesis the
  difference of the corrected degree-two pullbacks (`cochainTwo`) of the first
  Chern cocycle along \(L_1\) and \(L_2\) is the total boundary of
  \((\varphi,-\mathrm{dlog}\,w)\). Here \(\varphi_\tau\) is the additive
  coordinate `unitDelta` of the ratio of \(P^{(2)}_\tau(0;0,1)\) to the twisted
  \(P^{(1)}_\tau(0;0,1)\) (`pairRatioCochain`), and \(\mathrm{dlog}\,w\) is
  `chartDlogCochain`.
- `degreeTwoQuotientPullback_firstChern_eq_of_congruentPair`: consequently
  the two corrected pullbacks `degreeTwoQuotientPullback` agree on the class
  of the first Chern cocycle.

## Proof

The two cochains are compared component by component.

- **Two-forms.** Both two-form components vanish, and the boundary has two-form
  component \(-d(\mathrm{dlog}\,w)=0\).
- **One-forms.** The one-form components are the logarithmic differentials of
  the two pulled-back transitions. They differ by the Čech boundary of
  \(-\mathrm{dlog}\,w\) and the differential of \(\varphi\)
  (`dlog_sub_eq_d_unitDelta`).
- **Functions on triple overlaps.** Here the components are the contractions of
  the logarithmic differential on the last edge against the differences of
  the local lifts (`contractDifferenceOne_dlog`). The Čech boundary of
  \(\varphi\) is computed with `unitDelta_cocycle`, applied to two
  multiplicative cocycles: the second system's transitions at the first
  vertex, and the twisted transitions of the first system. Splitting off the
  change of vertex with `unitDelta_mul` gives the required identity.

Corrected pullback along a morphism of the reduction is the construction of
Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, 14 March
2021 revision, Proposition 2.1.6.4 (printed pp. 133–135); its application to
the Poincaré bundle is the discussion in §2.2.4 (printed p. 156). The formula
comparing the corrected pullbacks of the first Chern class along two
morphisms of the reduction is this module's extension of these constructions.
