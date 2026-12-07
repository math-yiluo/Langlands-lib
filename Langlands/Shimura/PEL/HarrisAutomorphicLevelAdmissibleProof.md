# Proof of admissibility of Harris automorphic forms at a fixed level and infinitesimal character

Lean module: `Langlands.Shimura.PEL.HarrisAutomorphicLevelAdmissibleProof`.

The theorem `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.harrisAutomorphicLevelAdmissible`
proves `HarrisAutomorphicLevelAdmissibleStatement D C` (module
`Langlands.Shimura.PEL.HarrisAutomorphicLevelAdmissible`) for all central simple unitary data
`D` and Harris signature charts `C`, with general `Φ` and `E F A : Type`: for a division algebra,
a subspace \(W\) of \(\mathcal A_{\chi_0}\) consisting of \(J\)-fixed forms on which the centre
of \(U(\mathfrak g_{\mathbb C})\) acts by scalars \(c(z)\) is admissible for \(K_\infty\).

The proof applies Harish-Chandra's finiteness theorem in its adelic form (Borel–Jacquet,
*Automorphic forms and automorphic representations*, Proc. Sympos. Pure Math. 33, part 1 (1979),
§4.3(i)) as it is proved in the Library for connected reductive group schemes over number fields:
`rationalHarishChandraFiniteness_of_leviCenterRestriction parabolicLeviCenterRestriction`, a
proof of `RationalHarishChandraFinitenessStatement`.

## The helper lemma

`finiteDimensional_of_injective_forall_mem`: an injective linear map \(\Lambda\) from a module
\(M\) into \(d\)-tuples of functions, all of whose coordinates lie in a finite-dimensional
subspace \(P\), makes \(M\) finite over \(\mathbb C\) (\(M\) embeds into \(P^d\)).

## The proof

Fix \(\chi_0\), \(J\), \(c\), \(W\), \(d\) and \(\tau\).

1. If \(W\) has no nonzero element, every intertwiner is zero and the space of intertwiners is
   \(\{0\}\).
2. Otherwise pick \(\varphi_0\neq0\) in \(W\); then \(c\) is a character \(\chi\) of the centre
   (`envelopingCenterCharacter`). Let \(G=\)`D.rationalGroupScheme`, connected reductive by
   `rationalSimilitudes_connectedReductive`, hence affine and smooth. Choose a closed matrix
   embedding \(\rho\) of \(G\) (`Langlands.Plancherel.exists_isClosedSubgroup_fin_succ`), a
   relative dimension (`exists_smoothOfRelativeDimension`) and the differential commutator
   (`adelicDifferentialCommutator_of_smooth`). Take the finite level \(L\) to be the preimage of
   \(J\) under `D.finiteAdelicPointsContinuousEquiv`; the maximal compact subgroup \(H\) and the
   element \(a\) of `exists_isMaximalCompact_archimedeanCentralizer_coset`; the ideal \(I\) of
   the adelic enveloping centre to be the kernel of \(\chi\) transported by
   `D.centerEquiv C hsmooth`, of finite codimension (`finite_quotient_ker_algHom`); and the
   finite-dimensional space of \(K_\infty\)-types \(E=\)`matrixCoefficientSpace τ H a`. The
   finiteness theorem then says that the span \(P\) of the functions \(f\) on \(G(\mathbb A)\)
   that are left invariant under the rational points, adelic smooth, of moderate growth, right
   \(L\)-invariant, annihilated on their infinite slices by \(I\), and whose right
   \(H\)-translates lie in \(E\), is finite-dimensional.
3. Send an intertwiner \(T\) to the \(d\)-tuple \(\Lambda T\) with coordinates
   \(g\mapsto (T e_i)(\Psi g)\), where \(e_i\) is the \(i\)-th standard basis vector and
   \(\Psi=\)`D.adelicPointsContinuousEquiv`. \(\Lambda\) is linear and injective, since \(\Psi\)
   is bijective and a linear map on \(\mathbb C^d\) is determined by its values on the standard
   basis.
4. Each coordinate of \(\Lambda T\) lies in \(P\), by the module
   `Langlands.Shimura.PEL.HarrisAutomorphicGroupSchemeTransport` and
   `Langlands.Shimura.PEL.HarrisAutomorphicCharacterGrowth` applied to \(\varphi=Te_i\in W\):
   rational invariance (`isLeftInvariantUnder_automorphicForm`); adelic smoothness, from
   continuity (`continuous_automorphicForm`), smooth infinite slices
   (`functionInfiniteSlice_automorphicForm` and `D.adelicSlice`) and right invariance under the
   open subgroup \(L\) (`automorphicForm_mul_ofFinite`, using that \(W\) is \(J\)-fixed); moderate
   growth (`hasModerateGrowthFunction_automorphicCharacterForm`, using
   \(W\subseteq\mathcal A_{\chi_0}\) and that \(A\) is a division algebra); right
   \(L\)-invariance again; annihilation by \(I\) (`plotSmoothCenterAction_automorphicForm`); and
   \(K_\infty\)-types in \(E\) (`mem_matrixCoefficientSpace`).

By the helper lemma the space of intertwiners is finite-dimensional, which is admissibility.
Continuity of \(\tau\) is not used.
