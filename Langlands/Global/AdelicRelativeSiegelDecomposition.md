# Points of a relative Siegel set as translated Levi Siegel points

Module `Langlands.Global.AdelicRelativeSiegelDecomposition` works with the
standard parabolic family of a connected reductive group \(G\) over a number
field, a standard parabolic \(P_J=M_JU_J\) indexed by a set \(J\) of simple
roots, the Levi inclusion \(j:M_J\to G\), and a subgroup \(K\) of
\(G(\mathbb A)\) giving the Iwasawa decomposition for the minimal standard
parabolic \(P_0\). Heights are the minimal Iwasawa heights
\(H_0\) of `ArthurTruncation.height`, read in the real cocharacter space of
the maximal split torus \(T_0\). On \(M_J\) they are taken for the minimal
standard parabolic of \(M_J\) and the projected compact
\(K_J=\pi(P_J(\mathbb A)\cap K)\) of
`StandardParabolicFamily.projectedLeviCompact`.

## Additivity of root evaluations

`eval_height_parabolic_mul` shows that for a character \(\alpha\) of \(T_0\),
\(\alpha(H_0(qg))=\alpha(H_0(q))+\alpha(H_0(g))\) for \(q\) in
\(P_0(\mathbb A)\). The character is lifted along the bijective restriction
from characters of \(P_0\) to characters of \(T_0\), and the Iwasawa height
is additive under left translation by \(P_0(\mathbb A)\).
`eval_height_torus_mul` is the case \(q=t\in T_0(\mathbb A)\), where
\(\alpha(H_0(t))\) is the character logarithm of \(t\) at \(\alpha\).

## The split component of the Levi

`StandardParabolicFamily.exists_splitComponent_torusFactor` factors the
split component \(A_J\) of the centre of \(M_J\) through \(T_0\). The image
of its real cocharacter space is the annihilator of \(J\). This is the
central-direction part of `standardLeviCentralDirections`.

`StandardParabolicFamily.map_positivePointMap_mem_positiveCentralTorusPoints`
shows that \(j\) maps the positive points of \(A_J\) into the positive central
torus of \(M_J\) (`positiveCentralTorusPoints`): they come from positive
points of \(T_0\) and are central in \(M_J\).

## The decomposition

`StandardParabolicFamily.exists_relativeSiegel_decomposition` fixes compact
factors \(C\) of \(G\) (\(\Omega_N\subseteq N_0(\mathbb A)\),
\(\Omega_M\subseteq M_0(\mathbb A)^1\)) with compact subgroup \(K\). It
constructs compact factors of \(M_J\) with compact subgroup \(K_J\) and a
compact subset \(\Omega\) of \(G(\mathbb A)\). Let \(\Delta_0^J\) be the set of
simple roots of \(M_J\), and let \(x\) lie in the Siegel set
\(S^{P_J}(T_1,C)\), defined by \(\beta(H_0(a)-T_1)>0\) for \(\beta\in J\)
(`ArthurTruncation.siegelSet` for a finite set \(SR\) with underlying set
\(J\)). Then

\[
x=u\,j(z\,y)\,k,
\]

with \(u\in U_J(\mathbb A)\), \(z\) the image of a positive point of
\(A_J\), \(y\) a norm-one point of the Siegel set of \(M_J\) for
\(\Delta_0^J\) at the same \(T_1\), and \(k\in K\). Moreover
\(j(zn_1)=gxk^{-1}\) for a norm-one \(n_1\in M_J(\mathbb A)\) and some
\(g\in\Omega\), and \(\beta(H_0(x))=\beta(H_{M_J}(y))\) for every
\(\beta\in J\).

The proof writes \(x=n\,m\,a\,k\) with \(n\in\Omega_N\), \(m\in\Omega_M\),
\(a\) a positive point of \(T_0\) and \(k\in K\).

- The compact factors of \(M_J\) are the image of \(\Omega_N\) under the
  Levi projection of \(N_0\to P_J\to M_J\), which lands in the unipotent
  radical of the minimal standard parabolic of \(M_J\), and the image of
  \(\Omega_M\) under the identification of the minimal Levi \(M_0\) of \(G\)
  with that of \(M_J\). The set \(\Omega\) is the set of inverses
  \((n m)^{-1}\).
- The image \(m'\) of \(a\) in \(M_J(\mathbb A)\) splits as \(z\,n_1\), with
  \(z\) its positive split-component factor and \(n_1\) of norm one
  (`positivePointMap_mul_normOneFactor`). Through the factorization of
  \(A_J\), the factor \(z\) is the image of a positive point \(s\) of \(T_0\).
  Every root in \(J\) has character logarithm \(0\) at \(s\), because the
  cocharacter image of \(A_J\) is the annihilator of \(J\). Hence
  \(a'=s^{-1}a\) is a positive point of \(T_0\) whose image in \(M_J\) is
  \(n_1\), and the roots in \(J\) take the same values at \(a'\) and \(a\).
- The element \(n\,j(m\,m')\) of \(P_J(\mathbb A)\) has radical-first
  coordinates \(u\,j(\pi(\cdot))\), so \(x=u\,j(z\,y)\,k\) with
  \(y=\pi(n)\,m\,a'\), using centrality of \(z\) in \(M_J\).
- The point \(y\) lies in the Siegel set of \(M_J\): its factors are the
  projection of \(n\), the image of \(m\), the positive torus point \(a'\),
  which satisfies the Siegel inequalities for the simple roots of \(M_J\)
  (these are the roots in \(J\)), and the identity of \(K_J\). Each factor
  has norm one, so \(y\) has norm one.
- The equation \(j(zn_1)=j(m')=a=(nm)^{-1}x\,k^{-1}\) is the definition of
  \(x\).
- For the heights, right \(K\)-invariance removes \(k\), and
  `Idempotence.height_radical_mul` removes \(u\in U_J(\mathbb A)\). Torus
  additivity and the vanishing of the roots of \(J\) at \(s\) remove \(z\).
  Finally `StandardParabolicFamily.height_map_levi_eq_projected` identifies
  the ambient height of \(j(y)\) with the height of \(y\) in \(M_J\).

## Sources

J. Arthur, *A trace formula for reductive groups I: terms associated to
classes in \(G(\mathbb Q)\)*, Duke Math. J. 45 (1978), §6, printed p. 941,
(article PDF p. 31), defines the Siegel sets \(S^{P_1}(T_0,\omega)\) with
inequalities only for the roots of \(\Delta_0^{P_1}\). The registered article
is `arthur-1978-trace-formula-reductive-groups-I`, SHA-256
`80ec482ea894e3af960e79cc1316ac2c2e806ad466f92c106650a59a0b2f17cc`.

J. Arthur, *An introduction to the trace formula* (2005), printed pp. 23–24
(volume PDF pp. 35–36), gives the Iwasawa decomposition and the height
\(H_P\). The registered volume is
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.

The decomposition \(x=u\,j(zy)\,k\) and the comparison of root values are
derived here from these definitions, the Levi decomposition of \(P_J\) and
the structure of the split component of \(M_J\).
