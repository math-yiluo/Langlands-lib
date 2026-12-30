# Homology pushforward in the trace comparison

`TraceHomologyLiftStatement` retains the map of parameter complexes when
restricting a family action to a smooth proper group on a fibre.
This is a derived comparison for Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§7.4.1–4 (printed pp. 117–118), the trace and freeness
arguments on pp. 122–124, and the use of cap products on pp. 129–130.
The extra factorization of the point and the explicit isomorphisms record
how the comparison can be used on a restriction of the base.

Let ℓ be prime and let K be a field of positive prime characteristic
different from ℓ. Work with separated schemes of finite type over K.
Let g from P to S be smooth of relative dimension d and f from X to S
proper. Both pairs (p,q) and (p,m) identify Z with the fibre product of P
and X over S. Fix a K-point r of S, with pullback squares giving fibres
P₀ and M and maps h and t to P and X. Assume M proper. Take a proper
group scheme G smooth of dimension e, a map l from G to P₀ and an action
a of G on M. Assume that for all test schemes over K, a point of Z with
p-coordinate h(l(u)) and q-coordinate t(x) has m-coordinate t(a(u,x)).

Take any geometric action endomorphism b for the two product squares on
the pullback along g of the compact image of the unit along f. Factor r
on underlying schemes through any topologically Noetherian Y by w followed
by y. The conclusion provides a single map j from the homology complex
of G to the iterated pullback of the relative homology complex of g.
It satisfies both of the following properties.

* `IsTraceHomologyLift` uses `pullVia` to undo the factorization, then
  applies an invertible compact base change map with Tate comparison
  preserving the smooth trace. The resulting composite is a homology
  pushforward along l in the sense of `IsHomologyPush`. In particular it
  is induced by a map over P₀ and preserves the smooth traces, with
  dimensions e and d respectively.
* Restrict the iterated pullback of `actionIntegral` for b along j in
  the first tensor factor. It satisfies `RealizesActionTrace` for a.
  Under an isomorphism with the compact image for M, for each compatible
  Tate and homology identification the product integral for the action
  realizes the cap operators. Each first homology class has a generator
  from the shifted unit giving the required formula in every degree.

Keeping the pushforward in the first property makes it possible to test
its image on homology independently of the action formula. The statement
imposes no bijectivity condition on that image modulo a radical.
