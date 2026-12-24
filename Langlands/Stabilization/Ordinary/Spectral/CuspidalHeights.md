# Geometric cuspidality on every height slice

Arthur, *A stable trace formula III*, §3, p. 34, obtains cuspidality
by descent. In the proof of Lemma 4.3, pp. 56–58 and 59–60, properly
induced terms drop out of the expansion on the local class. This
module relates these steps using `Geometric.IsCuspidalOn` from
`LocalAlmostEpsilon` and the local Schwartz convention of
Mœglin–Waldspurger, vol. 2, VIII.1.7, pp. 950–952.

For each semisimple parameter $c$ let $\mathrm{Ind}(c)$ consist of
specified geometric distributions supported at $c$. `inducedKernel`
is the intersection of their kernels on compact orbital classes.
Suppose heights factor through a locally constant map $h$ on the
parameter space. Then `component_mem_inducedKernel` puts **each**
height component of a cuspidal almost compact class in this intersection.
At height $h(c)$ the desired vanishing is precisely the cuspidality
hypothesis. A component at a different height has zero orbital
evaluations near $c$, since the heights there equal $h(c)$. Every
distribution supported at $c$ therefore kills that component.

`comp_mem_annihilator` gives a criterion for a functional factored
through a constant term map to kill this kernel. It suffices that all
orbital evaluations of the map be among the specified distributions.
Their vanishing forces the image to be zero by the definition of the
target orbital quotient.

`rapid_mod_induced` writes a functional in the sum of the character
span and the annihilator of `inducedKernel` as two summands. The second
has every height coefficient zero, and `LocalSchwartz` handles the
first. `rapid_cuspidal_difference` applies this to a cuspidal class
equal to a compact class minus a Schwartz correction on a discrete
height group. Cuspidality is needed only on the difference. The
character decomposition and the Schwartz property for the chosen
family remain hypotheses.
