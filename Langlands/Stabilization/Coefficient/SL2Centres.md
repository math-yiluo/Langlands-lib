# The dual centres for the quadratic torus in SL₂

Let $F$ be a number field, $E$ an intermediate field of $\overline F/F$
of degree two, and $\Gamma=\mathrm{Gal}(\overline F/F)$. The degree gives
$[\Gamma:\Gamma_E]=2$ by `IntermediateField.finrank_eq_fixingSubgroup_index`.
The subgroup is open by finite dimensionality. The Galois realization
`slTwoDatum E h` applies [SL2EllipticTorus.datum](../../Endoscopy/Data/SL2EllipticTorus.md)
to this subgroup. The twist and character are trivial. In the adjoint
representation of $\mathrm{PGL}_2(\mathbb C)$ the dual torus consists of
$t(u)=\operatorname{diag}(u,1,u^{-1})$. A lift of the nonidentity coset
acts by $u\mapsto u^{-1}$. This is the dual of $T=\mathrm{Res}^1_{E/F}\mathbb G_m$,
whose cocharacters are the pairs $(a,-a)$ with the two entries exchanged by
quadratic conjugation.

`SL2CentresStatement` asks for [GlobalData](Global.md) with projection the
identity. `SL2Coordinates` prescribes the zero module for the ambient centre
up to isomorphism and a generator of the endoscopic character lattice whose
evaluation is the upper left entry. Its action has kernel $\Gamma_E$ and is
negation on the other coset. The target also identifies the ambient centre
with the trivial subgroup, the fixed endoscopic centre with $\{1,t(-1)\}$,
and the kernel of the outer action with the torus. These are conclusions
about the actual matrix subgroups. This module states those claims.

## Relation to the coefficient

Labesse and Langlands, *L-indistinguishability for SL(2)*, §5, printed
p. 756, identify the nontrivial endoscopic group as $T$ and use the
$\mathrm{Gal}(E/F)$-invariant complex characters of $X_*(T)$. The factor
immediately before (5.9) is $\tfrac14$ when summing over all regular
$\gamma\in T(F)$ for one $T$ per quadratic extension. The two groups
above give the central and outer factors for the comparison with
$\tau_1(G)\tau_1(T)^{-1}|\mathrm{Out}_G(T)|^{-1}$ in Kottwitz, *Stable
trace formula: elliptic singular terms*, §9.4, printed p. 393. The formula
uses the relative Tamagawa number and the induced outer action. No volume
is included in these central subgroups.

- `labesse-langlands-1979-l-indistinguishability-sl2`, SHA-256
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`.
- `kottwitz-1986-elliptic-singular-terms`, SHA-256
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`.
