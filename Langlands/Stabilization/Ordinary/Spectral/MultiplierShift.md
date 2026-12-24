# Imaginary translations of invariant multipliers

The proof of Proposition 10.5 in Arthur, *A stable trace formula I*,
p. 142, uses a multiplier on the auxiliary space whose transform agrees
with the original one at translated parameters. The radius used for
the auxiliary evaluation on p. 101 is $t+d$.

`Multiplier.Shift ρ σ` treats the case where an isometry
$e:V'\simeq V$ identifies the two Euclidean spaces, each auxiliary
Weyl action corresponds to a source action, and the translation
$\eta$ is purely imaginary and fixed by the auxiliary Weyl group.
Take $d=\|\operatorname{Im}\eta\|$. The explicit multiplier is
$$
g'(v')=\exp(-\eta(v'))g(e v').
$$
Smoothness, the support radius bound and invariance follow from the
corresponding properties of $g$ and the assumptions on $e,\eta$.
Changing variables by the volume preserving isometry shows that its
transform at $z'$ is the transform of $g$ at
$(z'-\eta)\circ e^{-1}$. This proves the desired identity at
$z'=z\circ e+\eta$.

The inverse change of parameter takes the auxiliary Hermitian strip to
the source strip of the same width. Purity of the imaginary translation
preserves the real part bound, and a witness to the Hermitian condition
gives a corresponding witness under the source Weyl action.
The operator norm triangle inequality bounds the imaginary norm at
$z'$ by that at the inverse image plus $d$. Thus a transform bound beyond
$R$ transports to a bound beyond $R+d$. `Shift.estimate` translates
finite tail sets by $d$ and translates finite truncation sets back by
$-d$. It transfers the entire estimate if the evaluations agree at
these paired radii on the two multipliers.

The isometric identification, the translation data and agreement of
evaluations are hypotheses in this application. The norm inequality
alone gives no equality of radii of individual infinitesimal characters.
