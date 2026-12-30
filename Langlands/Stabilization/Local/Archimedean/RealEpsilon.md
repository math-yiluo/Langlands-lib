# The global real map $\epsilon^K_{\tilde M}$

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.8.2–3, printed pp. 1112–1117, define the global map by
subtracting an almost compact term from a compact one. This module uses
`RealKData` with fixed Haar measures. The ambient classes `C.Q` are the
compact finite inputs of IX.8.3. The bottom space `D.V ⊥` has projections
to the almost compact invariant quotients of the components. The orbital
coordinates are those of `RealComponentChart` and `RealDefectLink`.

`Locus` specifies semisimple points and the elliptic part of each
component's regular orbital generators. Here one takes the regular
sets to consist of individual orbital generators strongly regular in
the ambient group. Every generator must meet the saturation of every
neighbourhood of some semisimple point, have a transfer presentation,
and the evaluations together must separate classes. `Cusp` means
vanishing on nonelliptic generators. `Realizes f q` is the identity
$$
 I^{\tilde M}(\gamma,q)=I^{K\tilde G,\mathcal E}_{K\tilde M}(\gamma,f)
                         -I^{K\tilde G}_{K\tilde M}(\gamma,f)
$$
on these generators for every presentation. The statement is in orbital
coordinates, with no additional assertion about distributions outside
the prescribed regular sets.

`RealLevi.smoothCompact` uses the image of **all** smooth compact tests
in the almost compact quotient. `FullCompact` checks membership in this
image component by component. By contrast, `FiniteTypes` checks
membership in the image of the almost compact tests with finite compact
types. A `Correction` is a `FullCompact` class with orbital values given
by the compact defect. Given existence for all inputs, `correction`
chooses one and `epsilon` is defined by
$$
 \epsilon^K_{\tilde M}(f)=\operatorname{correction}(f)
             -({}^c\theta^{\mathcal E}(f)-{}^c\theta(f)).
$$

`RealEpsilonStatement` takes the following inputs.

* `ComponentLink` and `CompactBound` are the conclusions for components
  in `RealDefectLinkStatement`.
* `LocalRepresentatives` is the local conclusion of IX.8.2 for the
  inputs here. At each semisimple point a compact cuspidal class
  represents the invariant defect on generators meeting a neighbourhood
  up to twisted conjugacy.
* `Partitions` is the geometric partition of unity input used on p. 1116.
  For any compact set and any system of neighbourhoods it supplies finite
  cutoffs acting on the classes, supported on the chosen component,
  subordinate to the neighbourhoods on orbital values and summing to one
  on orbits meeting the compact set. The operators take almost compact
  classes to compact classes. This condition is independent of the defects.
* The compact theta difference is cuspidal and has finite types, as in
  the opening of IX.8.3.

The conclusion gives existence of the correction, linearity and
cuspidality of both maps, and uniqueness for both orbital identities.
It gives the preliminary decomposition of epsilon into a compact
cuspidal term and an almost compact cuspidal term with finite types.
The assertion of finite types for epsilon itself belongs to IX.8.9.
