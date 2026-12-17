# The greatest stratum and the full monodromy pair

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 5.4.8
(printed p. 97), gives $(I_{\psi_G},W_{\psi_G})=(W,W\rtimes\Theta)$
when $\deg D>2g$. In `PointedMaximalStatement` the Weyl factor is
`SemidirectProduct.rightHom.ker` and the full group is the top subgroup.
The finite group `Γ` labels the deck transformations of the chosen
splitting cover. The outer torsor defining the toral bundle can have a
larger structure group `Θ`.

The statement uses the actual toral bundle twisted by $D$. In a line
frame its Weyl action is the one given by `ToralTwist.Weyl`. The
coordinates `F.coord` are obtained in a single outer frame on the
splitting cover. The hypotheses allow any invariant finite flat
surjective toral map satisfying the indicated conditions. The geometric
input from §§4.7.1 and 4.7.5 is a nonempty open `V` of the represented
base on which the cameral curve is smooth and its pullback to the
splitting cover is connected, tested at rational points over the
algebraically closed field.

For any frontier stratification carrying `IsPointedMonodromy` the
assertion gives the full pair at every rational pointed parameter over
`V`. It also gives a greatest index with this pair. The stratifications
of §5.3.3 receive these labels from `PointedMonodromyStatement`.

To see the role of the roots, consider the split cameral curve at one
such parameter. Smoothness makes the curve its own normalization, and
connectedness makes the component stabilizer the full group. Pull the
outer frame back to that curve and evaluate the roots at the tautological
toral lift as in `ToralWallSectionStatement`. The resulting sections of
the pullback of $D$ have zeros by `MaximalMonodromyStatement`. Each
reflection fixes such a zero since it acts trivially on the outer frame.
These reflections generate the Weyl factor, which is also the upper
bound on inertia. The existence of a pointed lift over `V` uses
`PointedSmoothLocusStatement`, and the greatest stratum exists by
irreducibility of the pointed space. Monotonicity then gives its pair.
