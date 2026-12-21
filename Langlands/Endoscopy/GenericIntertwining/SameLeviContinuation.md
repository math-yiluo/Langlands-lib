# Meromorphic families of same-Levi operators and their normalized values

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3,
pp. 82–83. For an irreducible unitary representation \(\pi\) of \(M(F)\) and
\(\lambda \in \mathfrak a^*_{M,\mathbb C}\), Arthur twists
\(\pi_\lambda(m) = \pi(m) e^{\lambda(H_M(m))}\) and considers the operator
\(J_{P'|P}(\pi_\lambda) : \mathcal H_P(\pi) \to \mathcal H_{P'}(\pi)\) between
spaces that do not depend on \(\lambda\), which intertwines
\(\mathcal I_P(\pi_\lambda)\) and \(\mathcal I_{P'}(\pi_\lambda)\). It is
"defined as a meromorphic function of \(\lambda\) by analytic continuation of
an integral, taken over the space (2.3.7)
\(N_{P'}(F) \cap N_P(F) \backslash N_{P'}(F)\), which converges absolutely for
\(\mathrm{Re}(\lambda)\) in an affine chamber" (p. 82). The normalized operator is
(2.3.8) \(R_{P'|P}(\pi_\lambda,\psi_\lambda) = r_{P'|P}(\psi_\lambda)^{-1}
J_{P'|P}(\pi_\lambda)\). Proposition 2.3.1 (p. 83) adds that
\(R_{P'|P}(\pi_\lambda,\psi_\lambda)\) is analytic for purely imaginary
\(\lambda\), so that its value \(R_{P'|P}(\pi,\psi) = R_{P'|P}(\pi_0,\psi_0)\) at
\(\lambda = 0\) is defined.

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), Théorème IV.1.1
(p. 278): for \(\pi\) of finite length, the integral defining
\(J_{P'|P}(\pi \otimes \chi)\) converges for \(\chi\) in a cone of unramified
characters, and the operator so defined is rational in \(\chi\).

## Contents

The module works with a family of representations `π : Λ → Representation ℂ M V`
of a subgroup `M` on one complex vector space `V`, indexed by a complex normed
space `Λ` of parameters, and with families `J : ∀ s, SameLeviFamily M (π s)` of
same-Levi operators (module `Langlands.Endoscopy.GenericIntertwining.SameLeviFamily`).
For `Q : LeviParabolic M` the sections of `I_Q(π_s)` are
`Q.toParabolic.sections (π s)`. A subgroup `K` of the group plays the role of a
good maximal compact subgroup.

- `LeviParabolic.Flat Q K π f`: the family `f s` of sections of `I_Q(π_s)` has a
  restriction to `K` that does not depend on `s`.
- `LeviParabolic.HasFlatExtensions Q K π`: for every parameter `s₀`, every section
  of `I_Q(π_{s₀})` is the value at `s₀` of a flat family.
- `SameLeviFamily.HolomorphicAt K S π R s₀`: for `Q, Q'` in `S` and every flat
  family `f_s` of sections of `I_Q(π_s)`, there are finitely many functions `a_i`
  analytic at `s₀` and flat families `h_i` of sections of `I_{Q'}(π_s)` such that
  `(R_s)_{Q'|Q} f_s = Σ a_i(s) h_i(s)` for all `s` near `s₀`.
- `SameLeviFamily.MeromorphicOn K S π J`: for `Q, Q'` in `S` there is an entire
  function `D` on `Λ`, not identically zero, such that for every flat family
  `f_s` there are finitely many entire functions `a_i` and flat families `h_i`
  with `D(s) (J_s)_{Q'|Q} f_s = Σ a_i(s) h_i(s)` wherever `D(s) ≠ 0`. The
  denominator `D` depends on the pair `Q, Q'` but not on `f`.
- `SameLeviFamily.RealizesOn S π μ J`: for `Q, Q'` in `S` there is a nonempty open
  set of parameters on which `(J_s)_{Q'|Q}` is given, on all sections and at every
  point, by the integral over `(N_Q ∩ N_{Q'}) \ N_{Q'}` for the measure `μ Q Q'`
  (`LeviParabolic.Realizes`, module `Langlands.Endoscopy.GenericIntertwining.SameLevi`).
- `SameLeviFamily.IsNormalizedValue K S π J r s₀ R`: with `r s Q Q'` standing for
  the normalizing factor \(r_{Q'|Q}\) at `s`, the family `R` of operators for
  `π_{s₀}` is the value at `s₀` of `r_s⁻¹ J_s` on `S`: there is a family `R'_s`,
  holomorphic at `s₀` on `S`, with `R'_{s₀} = R` on `S × S`, and a neighbourhood
  `U` of `s₀` containing an open set `O` dense in `U` such that
  `(R'_s)_{Q'|Q} = r_{Q'|Q}(s)⁻¹ (J_s)_{Q'|Q}` for `s ∈ O` and `Q, Q'` in `S`.
- `SameLeviFamily.PlancherelOn S π J r`: for `Q, Q'` in `S` there is a dense open
  set of parameters on which
  `(J_s)_{Q|Q'} ∘ (J_s)_{Q'|Q} = r_{Q|Q'}(s) r_{Q'|Q}(s) · id` on `I_Q(π_s)`.

## Origin of the definitions

*Compact picture.* Arthur's spaces \(\mathcal H_P(\pi)\) are independent of
\(\lambda\) because a section of \(\mathcal I_P(\pi_\lambda)\) is determined by
its restriction to a maximal compact subgroup \(K\) with \(G = P K\), and this
restriction may be any function on \(K\) with the equivariance under
\(P \cap K\), which does not involve \(\lambda\) since \(H_M\) vanishes on
\(M \cap K\). In the Library's model a section is a function on the group, so
the identification is expressed by flat families: families of sections whose
restrictions to `K` do not depend on the parameter. For Arthur's twists
\(\pi_\lambda\), every section of \(\mathcal I_P(\pi_\lambda)\) lies in a unique
flat family (`HasFlatExtensions`, uniqueness coming from \(G = PK\)).

*Holomorphy and meromorphy.* An operator-valued function of \(\lambda\) on the
fixed space \(\mathcal H_P(\pi)\) is holomorphic (resp. meromorphic) when it sends
each fixed vector to a holomorphic (resp. meromorphic) family of vectors. The
definitions ask for finite expansions in flat families with analytic coefficients,
which is what the rationality of Théorème IV.1.1 of Waldspurger provides: for
admissible \(\pi\) the images of a fixed section lie in a finite-dimensional space
of sections over \(K\) fixed by an open compact subgroup, and the coefficients are
rational functions of the unramified character, hence, after clearing a common
denominator, entire functions of \(\lambda\).

*Realization by integrals.* The meromorphic family is the continuation of the
convergent integrals (2.3.7). `RealizesOn` records that `J_s` agrees with the
integrals on an open set of parameters; by the identity theorem a meromorphic
family is determined by its values there.

*Normalized value and identities of meromorphic families.* An identity between
meromorphic families holds as soon as it holds on a dense open set of parameters
(off the poles of the families involved). The normalized family
\(r^{-1} J\) is meromorphic, and its value at a parameter \(s_0\) where it is
holomorphic is the value at \(s_0\) of its holomorphic extension near \(s_0\).
`IsNormalizedValue` says exactly this: `R'` is a holomorphic family near `s₀`
that agrees with `r_s⁻¹ J_s` off a nowhere dense subset of a neighbourhood of
`s₀`. `PlancherelOn` is the identity \(J_{Q|Q'} J_{Q'|Q} = r_{Q|Q'} r_{Q'|Q}\)
of meromorphic families; it is the form in which the comparison of
\(J_{P|P'}J_{P'|P}\) with Plancherel densities enters the proof of
Proposition 2.3.1.

## Scope

- The parameter space `Λ` and the family `π_s` are arbitrary; the definitions do
  not require `π_s` to be Arthur's twists \(\pi_\lambda\). Hypotheses such as
  `HasFlatExtensions` are stated separately where they are used.
- No family `J_s` for a classical group is constructed here, and nothing is
  asserted about the classical models.
- `SameLeviFamily.HolomorphicAt` and `SameLeviFamily.MeromorphicOn` speak only
  about flat families of sections; they say nothing about sections at a single
  parameter that do not lie in a flat family.
