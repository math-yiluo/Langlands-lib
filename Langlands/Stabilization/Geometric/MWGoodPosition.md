# Good position for the ambient unit tests

`Langlands.Stabilization.MWGoodPositionStatement` concerns the finite set of
places where unit tests are inserted upon enlargement. It gives a choice of
the correction \(c\) in `System.OrdinaryPair.rows` at the level of
the ambient group. It also describes the effect of the corrected transporter
on a prescribed split torus and on the unit tests.

## Local coordinates

Let \(B,C\) be two inputs at the same \(V\) over a number field \(F\), with
equal triplets. For a second finite set \(W\), take the finite places \(v\)
in \(W\setminus V\). At each of them use the triplet equality to view both
subgroups \(K_v,K'_v\) in \(G(F_v)\) for the same local group \(G\). Fix an
adjoint quotient \(p:G\to G_{\rm ad}\) with its inner action, Borel Haar
coordinates \(dg\) as in `UnitPlace`, and a split subtorus \(i:A\to G\).
All these choices can depend on \(v\).

Suppress the place index. `Input.Positioned i K g` means that \(gKg^{-1}\)
is the group of integral points of a model in
`IsHyperspecialModelInGoodPosition` relative to \(i\). This requires a
connected reductive special fibre and a closed split torus over the valuation
ring which is maximal split on both fibres and through whose generic fibre
\(i\) factors.

## Conclusions

Assume `HyperspecialAdjointPositionStatement`, `HyperspecialUnitStatement`
and `HarmonicAnalysis.AdjointInnerHaarStatement` at the indicated universes.
There are simultaneous choices \(g_v,h_v\in G(F_v)\) positioning \(K_v\)
and \(K'_v\), respectively. For **any** such choices and any family
\(m_v\in G_{\rm ad}(F_v)\) carrying \(K_v\) onto \(K'_v\), there are
\(c_v\in G_{\rm ad}(F_v)\) stabilizing \(K_v\) with the following properties.

* In the chosen coordinates \(y=p(h)mc\,p(g)^{-1}\) acts trivially on
  \(i(A)\) on points over every \(F_v\)-scheme.
* In the original coordinates \(mc\) carries \(K\) onto \(K'\). For every
  \(z\in G(F_v)\) one has
  \[
  u_{K'}(\operatorname{Ad}(mc)z)=u_K(z),\qquad
  u_L=\mathbf 1_L\,dg(L)^{-1}.
  \]
  These are `Carries`, `second` and `first` for `ambientUnits B C e D m c`.

The pointwise assertion on the torus uses the two changes of coordinates.
In particular it does not assert that \(mc\) itself fixes the chosen torus.

## Origin and scope

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2 (`moeglin-waldspurger-2016-twisted-stabilization-2`), VI.2.2,
before and in the proof of (5), pp. 624–625, put the hyperspecial groups
in good position relative to a minimal Levi and compare two choices in its
apartments. For that application take \(A\) to be the split component
defining the Levi, base changed to the completion. The statement here is
a derived finite-place variant for the adjoint conjugacies of VI.5.2(1),
p. 694, in the ordinary setting of VI.5.5, p. 697.

The integral maximal split torus theorem and rational conjugacy of maximal
split tori give \(g,h\). Apply the local adjoint position assertion to the
two resulting models and transport its conclusion back. This gives a
transporter \(r\) in the original coordinates, so \(c=m^{-1}r\) stabilizes
the source. The unit assertion then follows by Haar invariance. The argument
only chooses elements at the added places. It supplies neither auxiliary
transport data nor the change of variables for weighted orbital integrals
in `Input.WeightedTransport`.
