# Lisse reduction systems as scalar-power cokernel systems

The module `Langlands.Geometry.LisseReductionStalk` shows that a lisse reduction system
(`EtaleFrobeniusCorrespondenceLefschetz.IsLisseReductionSystem`) has the algebraic properties
used by `Langlands.Cohomology.DivisibleSystem.PowerReductionDivisible`.

Let \(\mathcal O\) be a local ring with maximal ideal \(\mathfrak m\) and \(L\) an inverse system
of étale sheaves of \(\mathcal O\)-modules on a scheme \(X\). `IsLisseReductionSystem L` says:

1. each \(L_n\) is étale locally isomorphic to the constant sheaf
   \((\mathcal O/\mathfrak m^{n+1})^r\);
2. at every geometric point, the successor transition \(L_{n+1} \to L_n\) is surjective on stalks
   with kernel \(\mathfrak m^{n+1}\) times the stalk.

## Algebra of towers

Section `Algebra` concerns a tower \(N : \mathbb N^{op} \to \texttt{ModuleCat}\ \mathcal O\)
whose successor transitions are surjective with kernel the multiples of \(\varpi^{n+1}\). Then
\(\varpi^{n+1}\) kills \(N_n\), since \(N_n\) is the image of \(N_{n+1}\) and \(\varpi^{n+1}\)
maps into the kernel (`pow_smul_eq_zero`). For \(n \le m\), the transition \(N_m \to N_n\) is
surjective with kernel the multiples of \(\varpi^{n+1}\) (`transition_surjective_ker`). This
is proved by induction on \(m\). Suppose \(y \in N_{m+1}\) maps to zero in \(N_n\). By
induction its image in \(N_m\) is \(\varpi^{n+1} t(z')\) for a lift \(z'\), so
\(y - \varpi^{n+1} z'\) lies in the kernel \(\varpi^{m+1} N_{m+1}\) of the successor transition
\(t\).

Section `DVR` proves `quotient_pow_divisible`. Let \(\mathcal O\) be a domain, \(\varpi \ne 0\)
and \(\alpha + \beta = k + 1\). On \((\mathcal O/(\varpi)^{k+1})^r\), an element killed by
\(\varpi^\beta\) is \(\varpi^\alpha\) times an element. Componentwise,
\(\varpi^{k+1} = \varpi^\alpha\varpi^\beta\) divides \(\varpi^\beta a\), so \(\varpi^\alpha\)
divides \(a\).

## Sheaves

Write `stalk 𝒪 x` for the stalk at `EtaleGodement.geometricPoint X x`
(`Langlands.Geometry.EtaleStalkExact`). On stalks, the scalar action on a sheaf is the scalar
action on the stalk (`stalk_smul_apply`, from `Langlands.Cohomology.smallEtaleStalkLinear`).
Assume `hS : IsLisseReductionSystem L` and `hϖ : maximalIdeal 𝒪 = Ideal.span {ϖ}`.

- `exists_stalk_linearEquiv`: each stalk of \(L_k\) is \(\mathcal O\)-linearly isomorphic to
  \((\mathcal O/\mathfrak m^{k+1})^r\) for some \(r\). This follows from condition 1 and
  `EtaleRestrictionStalk.nonempty_sheafFiber_iso_of_restriction_iso`. The geometric point lies
  over \(x\) (`geometricPoint_base_default`).
- `stalk_succ`, `stalk_transition`: condition 2 at the geometric point over \(x\), with
  \(\mathfrak m^{n+1} \cdot N = \varpi^{n+1} N\)
  (`Langlands.Shimura.Coefficients.mem_principalPower_smul_top`), and then
  `transition_surjective_ker`.
- `isPowerCokernelSystem : IsPowerCokernelSystem ϖ L (· + 1)`: for \(n \le m\), \(L_m \to L_n\)
  is a cokernel of \(\varpi^{n+1}\). The composite with \(\varpi^{n+1}\) is zero on every stalk,
  so it is zero by joint faithfulness (`EtaleGodement.fibers_jointlyFaithful`). The sequence
  \(L_m \xrightarrow{\varpi^{n+1}} L_m \to L_n\) is exact and the transition is an
  epimorphism, both checked on stalks (`EtaleStalkExact`). An exact sequence whose second map is
  an epimorphism is a cokernel sequence (`ShortComplex.Exact.gIsCokernel`).
- `exact_pow_smul`: for a domain \(\mathcal O\) with \(\varpi \ne 0\) and
  \(\alpha + \beta = k + 1\), multiplication by \(\varpi^\alpha\) and by \(\varpi^\beta\) is exact
  on \(L_k\). On stalks this is `quotient_pow_divisible`, transported along
  `exists_stalk_linearEquiv`.
- `isFiniteLocallyConstant`: if \(\mathcal O\) is noetherian with finite residue field, every
  \(L_k\) is a finite locally constant étale sheaf
  (`Langlands.Cohomology.IsFiniteLocallyConstantEtaleSheaf`), since
  \(\mathcal O/\mathfrak m^{k+1}\) is finite (Mathlib's instance for local rings).

## Mathematical origin

SGA 4½, *Rapport sur la formule des traces* (`deligne-1977-sga4-half-cohomologie-etale`),
Definition 2.1 (printed p. 82), defines a \(\mathbb Z_\ell\)-sheaf on a noetherian scheme as a
projective system \((\mathcal F_n)_{n \ge 0}\) of constructible sheaves of
\(\mathbb Z/\ell^{n+1}\)-modules whose transitions induce isomorphisms
\(\mathcal F_n \otimes \mathbb Z/\ell^n \cong \mathcal F_{n-1}\). It calls such a system lisse
when every \(\mathcal F_n\) is locally constant. Local constancy does not make the levels flat.
For example, the system with every level the constant sheaf \(\mathbb Z/\ell\) and identity
transitions is lisse, yet its level \(n = 1\) is not flat over \(\mathbb Z/\ell^2\). Flatness
comes from 2.8 (printed p. 84): when the system is torsion-free, each level
\(\mathcal F \otimes \mathbb Z/\ell^n\) is flat over \(\mathbb Z/\ell^n\), with stalks free of
finite type. Section 2.11 (printed p. 85) replaces \(\mathbb Z_\ell\) by the valuation ring
\(\mathcal O_\lambda\) and \(\mathbb Z/\ell^n\) by \(\mathcal O_\lambda/\pi^n\).

The Library's `IsLisseReductionSystem` (module
`Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz`) states more than local constancy, in
two explicit clauses. First, each level \(L_n\) is étale-locally isomorphic to the constant
sheaf with value a finite free module \((\mathcal O/\mathfrak m^{n+1})^r\). Second, on every
geometric stalk the transition \(L_{n+1} \to L_n\) is surjective with kernel
\(\mathfrak m^{n+1} L_{n+1}\). The statements above are proved from these two clauses. The
cokernel description of the transitions (`isPowerCokernelSystem`) comes from the stalkwise
reduction clause. The scalar exactness (`exact_pow_smul`) and the finiteness of the levels
(`isFiniteLocallyConstant`) come from the local finite freeness clause.
