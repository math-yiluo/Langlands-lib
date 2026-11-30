# Siegel coverings for the intrinsic standard family of a standard Levi subgroup

Arthur fixes compact factors \(\omega\) and a point \(T_0\) such that
\(G(\mathbb A) = P_1(F)\,S^{P_1}(T_0,\omega)\) for every standard parabolic \(P_1\).
This module shows that such data pass to a standard Levi subgroup \(M_Q\), with the
intrinsic standard family of \(M_Q\) and the inverse image of the compact subgroup.

## Data

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type,
with affine structure morphism, and `fam` a standard parabolic family of `G`. Its fields
provide the connected reductivity of `G` (`fam.connectedReductive`), the maximal split torus
`fam.i : T → G` (`fam.maximalSplit`), the generic cocharacter `fam.ν` (`fam.generic`), and for
every standard index `Q` (a set of simple relative roots) the standard parabolic
\(P_Q\) (`fam.p Q : fam.P Q → G`), its Levi subgroup \(M_Q\) (`fam.l Q : fam.M Q → fam.P Q`)
and its unipotent radical \(U_Q\) (`fam.iU Q`). The family `fam.intrinsicStandardFamily Q`
(module `Langlands.Global.AdelicIntrinsicStandardFamily`) is the standard parabolic family of
\(M_Q\) given by the same maximal split torus and generic cocharacter inside \(M_Q\); by
`intrinsicStandardRootData` its simple relative roots are those in `Q`, and for \(J\subseteq Q\)
its standard parabolic, Levi and unipotent subgroup functors indexed by \(J\) are the inverse
images in \(M_Q\) of the ambient ones. The module registers as local instances that the
structure morphism of \(M_Q\) is affine (from the connected reductivity of the Levi), that
\(P_Q \to G\) is a closed immersion (`fam.isClosedImmersion_p`), and that multiplication
\(M_Q \times U_Q \to P_Q\) is an isomorphism (`parabolicRadical_isIso_subgroupMultiplication`).
`leviRetraction` is the retraction \(P_Q \to M_Q\) with kernel \(U_Q\).

Compact factors `C` for `G` consist of compact sets \(\Omega_N\subseteq N_0(\mathbb A)\) and
\(\Omega_M\subseteq M_0(\mathbb A)^1\), for the unipotent radical \(N_0\) and the Levi
subgroup \(M_0\) of the standard minimal parabolic \(P_0\), and a compact subgroup of
\(G(\mathbb A)\). `IsRationalCovering C` is Delorme's (7.1):
\(N_0(\mathbb A) = N_0(F)\,\Omega_N\) and \(M_0(\mathbb A)^1 = M_0(F)\,\Omega_M\).
`IsSiegelCovering hG hi hK hρ C T₁` (module `Langlands.Global.ArthurSiegelSetsStatement`) says
that \(G(\mathbb A) = P_1(F)\,S^{P_1}(T_1,\omega)\) for every standard parabolic \(P_1\), with
simple roots \(\Delta_0^{P_1}\), where the Siegel set \(S^{P_1}(T_1,\omega)\) is
\(\Omega_N\,\Omega_M\,\{a\in A_0(\mathbb R)^0 : \beta(H_0(a)-T_1)>0,\
\beta\in\Delta_0^{P_1}\}\) times the compact subgroup of `C`. Here `hK` is the Iwasawa
coverage \(P_0(\mathbb A)K = G(\mathbb A)\) and `hρ` the bijectivity of restriction of
rational characters from \(P_0\) to the torus (`fam.isIwasawaCompact_standardBot hK`,
`fam.bijective_restrictToTorus_bot`, and their analogues for the intrinsic family).
`IsMaximalCompactSubgroup F M K'` says that `K'` is compact and equal to every compact
subgroup of \(M(\mathbb A)\) containing it.

## Results

Four lemmas on subgroup functors, for a standard index `Q`:

- `leviComponent_comp_mem_of_radical_le`: if a subgroup functor \(\Phi\) of `G` contains
  \(U_Q\) and a point \(g\) of \(P_Q\) maps into \(\Phi\), then the Levi coordinate of \(g\),
  mapped to `G`, also lies in \(\Phi\). Indeed \(g\) is the product of its Levi coordinate and
  its radical coordinate (`leviComponent_mul_radicalComponent`), and the latter lies in
  \(U_Q\subseteq\Phi\).
- `range_comp_leviRetraction_le`: if \(h : H\to P_Q\) is a homomorphism whose image in `G`
  lies in such a \(\Phi\), then the image of \(h\) followed by the Levi retraction lies in the
  inverse image of \(\Phi\) in \(M_Q\). This is the previous lemma, point by point.
- `range_standardParabolic_le_parabolic`, `range_standardUnipotent_le_parabolic`: for
  \(S_1\subseteq Q\), the standard parabolic \(P_{S_1}\) and \(N_0\) lie in \(P_Q\).
- `range_radical_le_standardUnipotent`: for \(S_1\subseteq Q\), \(U_Q\) lies in the unipotent
  radical \(N_{S_1}\) of \(P_{S_1}\).

The last three follow from the order relations between standard parabolics
(`standardParabolicOrder`) and `standardUnipotent_le_standardParabolic`.

`IntrinsicSiegelCoveringStatement fam Q` (with `K` a subgroup of \(G(\mathbb A)\) and
\(K_Q\) its inverse image in \(M_Q(\mathbb A)\) under \(M_Q\to P_Q\to G\)) states: for every
proof `hK` of \(P_0(\mathbb A)K = G(\mathbb A)\) for the minimal parabolic `fam.p fam.bot`,
all compact factors `C` for `G` and \(T_0\) such that

- the compact subgroup of `C` is `K`,
- `IsRationalCovering C`,
- `IsSiegelCovering … C T₀` for the family `fam`,
- \(K_Q\) is a maximal compact subgroup of \(M_Q(\mathbb A)\),

and every proof `hKL` of \(P_0^{M_Q}(\mathbb A)K_Q = M_Q(\mathbb A)\) for the minimal parabolic
of the intrinsic family, there are compact factors `CL` for \(M_Q\) (with respect to the
minimal unipotent and Levi subgroups of the intrinsic family) whose compact subgroup is
\(K_Q\), with `IsRationalCovering CL`, and such that `IsSiegelCovering … CL T₁` holds for the
intrinsic family at every \(T_1\) with \(\alpha(T_1)\le\alpha(T_0)\) for all \(\alpha\in Q\).

`intrinsicSiegelCovering` proves it, with standard axioms only.

## Proof

Let \(\pi : P_Q\to M_Q\) be the Levi retraction.

*The factors.* The composite \(N_0\to P_Q\xrightarrow{\pi} M_Q\) lands in the minimal
unipotent subgroup \(N_0^Q = N_0\cap M_Q\) of the intrinsic family, by
`range_comp_leviRetraction_le` with \(\Phi = N_0\) (which contains \(U_Q\)) and the preimage
description of \(N_0^Q\); this gives \(\pi_N : N_0\to N_0^Q\). The inclusion of \(N_0^Q\) in
\(G\) factors through \(N_0\), giving \(s_N : N_0^Q\to N_0\) with \(s_N\) followed by the
inclusion \(N_0\to P_Q\) equal to the inclusion \(N_0^Q\to M_Q\to P_Q\); hence
\(\pi_N\circ s_N = \mathrm{id}\). The minimal Levi subgroups of the two families are the same
subgroup \(M_0\) of \(G\): the ambient \(M_0\) lies in \(M_Q\) and equals its own inverse
image there. Factoring the two inclusions through each other gives \(e\) from the ambient to
the intrinsic minimal Levi and \(e'\) back, with \(e\circ e' = \mathrm{id}\). Put
\(\Omega_N^Q = \pi_N(\Omega_N)\), \(\Omega_M^Q = e(\Omega_M)\) (on norm-one points) and
compact subgroup \(K_Q\), which is compact as a maximal compact subgroup. Images of compact
sets under the continuous adelic maps are compact.

*The rational coverings.* For \(n'\in N_0^Q(\mathbb A)\) write
\(s_N(n') = r\,\omega\) with \(r\in N_0(F)\) and \(\omega\in\Omega_N\); applying \(\pi_N\)
gives \(n' = \pi_N(r)\,\pi_N(\omega)\) with \(\pi_N(r)\) rational. For a norm-one point
\(m'\) of the intrinsic minimal Levi write \(e'(m') = r\,\omega\) with \(r\) rational and
\(\omega\in\Omega_M\); applying \(e\) gives \(m' = e(r)\,e(\omega)\).

*The Siegel coverings.* Let \(S_1\) be a set of simple roots of the intrinsic family, hence
\(S_1\subseteq Q\) and \(S_1\) is a set of simple roots of `G`, and let \(x\in M_Q(\mathbb A)\).
The ambient covering for \(P_{S_1}\) at \(T_0\) writes the image of \(x\) in \(G(\mathbb A)\)
as \(\gamma\,n\,m\,a\,k\) with \(\gamma\in P_{S_1}(F)\), \(n\in\Omega_N\),
\(m\in\Omega_M\), \(a\in A_0(\mathbb R)^0\) with \(\beta(H_0(a)-T_0)>0\) for
\(\beta\in S_1\), and \(k\in K\). The elements \(\gamma\), \(n\), \(m\) and \(a\) lift to
\(P_Q(\mathbb A)\) (through \(P_{S_1}\subseteq P_Q\), \(N_0\subseteq P_Q\), and through
\(M_Q\) for \(m\) and \(a\)), so \(k\) lifts to \(k_P = (\gamma\,n\,m\,a)^{-1}x\) in
\(P_Q(\mathbb A)\), with image \(k\) in \(K\). Applying \(\pi\), which fixes \(M_Q\), gives
\(x = \pi(\gamma)\,\pi_N(n)\,e(m)\,a\,\pi(k_P)\), where:

- \(\pi(\gamma)\) is rational in the standard parabolic of \(M_Q\) indexed by \(S_1\), by
  `range_comp_leviRetraction_le` with \(\Phi = P_{S_1}\), which contains \(U_Q\subseteq
  N_{S_1}\), and the preimage description of that parabolic;
- \(\pi(k_P)\in K_Q\), because the retraction maps \(K\cap P_Q(\mathbb A)\) onto \(K_Q\) when
  \(K_Q\) is maximal compact (`map_parabolicCompact_retraction`);
- for \(\beta\in S_1\), the height of \(a\) in the intrinsic family evaluates on \(\beta\) to
  the logarithm of the norm of \(\beta(a)\), as in `G` (`eval_height_positiveTorusMap`), so
  \(\beta(H_0(a)-T_1)\ge\beta(H_0(a)-T_0)>0\) by \(\beta(T_1)\le\beta(T_0)\).

Hence \(x\) lies in \(P^{M_Q}_{S_1}(F)\,S^{P^{M_Q}_{S_1}}(T_1,\omega^Q)\)
(`mem_siegelSet_iff`).

## Relation to the sources

J. Arthur, *A trace formula for reductive groups I: terms associated to classes in
\(G(\mathbb Q)\)*, Duke Math. J. 45 (1978), §6, p. 941, fixes \(\omega\) and \(T_0\) with
\(G(\mathbb A) = P_1(\mathbb Q)\,S^{P_1}(T_0,\omega)\) for every standard parabolic \(P_1\).
P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107, §7, fixes compact sets with the rational coverings (7.1) (journal p. 22) and proves
Theorem 7.1 by induction, applying it to \(M_Q\) at the base point
\(T_{0,M_Q} = T_0 - T_{0,Q}\) (p. 23; the application is in the proof of Lemma 7.2, p. 29).
Since the roots in `Q` vanish on \(\mathfrak a_Q\), that point satisfies the hypothesis
\(\alpha(T_1)\le\alpha(T_0)\) for \(\alpha\in Q\) with equality; this module does not form
the point. The passage of the Siegel and rational coverings to the Levi subgroup, used
implicitly there, is the content of this module; the proof through the Levi retraction is
the one written above. [Delorme 2023](https://doi.org/10.1016/j.aim.2023.109107)
