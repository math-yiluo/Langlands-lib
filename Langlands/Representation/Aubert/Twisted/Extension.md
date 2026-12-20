# Index-two extensions and the extended Aubert complex

The action of an index-two extension \(\tilde G = G\rtimes\langle\theta\rangle\) on the
normalized induction–Jacquet complex of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504),
Appendix B, §B.4. There `G` is a connected reductive group with an involution `θ` preserving a
pinning, and a representation \(\tilde\pi\) of \(\tilde G\) acts on each degree of the complex
of \(\pi=\tilde\pi|_G\): `G` acts as usual and `θ` acts by the signed map
\(\tilde X_t(\theta)\). This file builds that action from the semilinear maps of
[ComplexAction](ComplexAction.md).

## Index-two data

`IndexTwo H` records, for a subgroup `H` of a group `X`, an element `ε ∉ H` with `ε * ε = 1`
such that every `x` lies in `H` or satisfies `x * ε ∈ H`. Thus `H` has index two and
\(X = H \sqcup H\varepsilon\). No normality hypothesis is added: `conj_mem` derives
\(\varepsilon H\varepsilon \subseteq H\), and `mul_mem_iff` gives the parity rule
\(xy\in H \iff (x\in H \iff y\in H)\).

- `conjugation` is \(g\mapsto \varepsilon g\varepsilon\) as an automorphism of `H`. It is
  involutive (`conjugation_conjugation`), and `continuousConjugation` is the same map as an
  automorphism of topological groups when multiplication on `X` is continuous.
- `character` is the character of `X` with kernel `H`, valued in \(\{\pm1\}\subset\mathbb C^\times\)
  (`character_of_mem`, `character_of_not_mem`).

## Extending a representation

Let `ρ` be a representation of `H` and `E` a linear map with
\(E\,\rho(g) = \rho(\varepsilon g\varepsilon)\,E\) and \(E^2=1\). `extend` is the
representation of `X` given by \(x\mapsto\rho(x)\) for \(x\in H\) and
\(x\mapsto \rho(x\varepsilon)\,E\) for \(x\notin H\). Multiplicativity is checked in the four
cases of `mul_mem_iff`. Then:

- `extend_apply_of_mem` and `extend_comp_subtype`: the restriction to `H` is `ρ`;
- `extend_epsilon`: `ε` acts by `E`;
- `extend_isSmooth`: if `H` is open and `ρ` is smooth, the extension is smooth, since an open
  subgroup of `H` is open in `X`;
- `extend_map`: a linear map intertwining the restrictions to `H` and the two involutions
  intertwines the extensions;
- `extend_neg`: replacing `E` by `-E` twists the extension by `character`.

Conversely, for any representation `σ` of `X`, `σ ε` satisfies both hypotheses for the
restriction of `σ` to `H` (`restrict_epsilon`, `epsilon_epsilon`), and `extend_restrict`
recovers `σ`. So representations of `X` correspond to pairs \((\rho, E)\) as above.

## The extended complex

`terminalTwist_terminalTwist` is the terminal-quotient version of the involution law
`degreeTwist_degreeTwist` of [ComplexAction](ComplexAction.md).

In the section `Complex` the group of the complex is `H` itself, with the removed-root
families `P`, `M`, `U` and the hypotheses of [Complex](../General/Complex.md). The data are:

- `F : FamilyTwist P M U` whose automorphism is conjugation by `ε` (`hF`);
- an involutive root bijection `F.a` (`ha`);
- a smooth representation `A` of `H` with an involution `E` semilinear along `F.θ`
  (`hE`, `hEE`).

These are exactly the restriction of a representation of `X` to `H` and the action of `ε`.
`theta_theta` records that `F.θ` is involutive.

- `degreeExtension k` is `extend` applied to the degree-`k` representation of `H` and the
  signed degree map `degreeTwist` of `E`. `terminalExtension k` is the same for the terminal
  cokernel and `terminalTwist`. They restrict to the actions of `H`
  (`degreeExtension_apply_of_mem`, `terminalExtension_apply_of_mem`), and `ε` acts by the
  twisted maps (`degreeExtension_epsilon`, `terminalExtension_epsilon`).
- `differentialExtension` and `terminalProjectionExtension` are the signed differential and
  the terminal projection as intertwining maps of the extended actions. This is the
  equivariance of the differential in §B.4.
- `degreeExtension_isSmooth` and `terminalExtension_isSmooth` prove smoothness when `H` is
  open. `terminalExtensionObject` is the terminal cokernel as a smooth representation of `X`.
- `degreeMapExtension` and `terminalMapExtension` show that a morphism `A ⟶ A'` commuting with
  the involutions induces `X`-equivariant maps of degrees and of terminal cokernels.

Neither irreducibility nor any character identity is proved here.
