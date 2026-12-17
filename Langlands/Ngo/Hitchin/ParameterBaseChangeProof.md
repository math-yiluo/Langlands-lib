# Base change of the generically regular parameter scheme

`Langlands.Ngo.Hitchin.parameterBaseChange` proves
[`ParameterBaseChangeStatement`](ParameterBaseChange.md). Ngô defines
$\mathcal A^\heartsuit$ as the image of the regular semisimple open in the
curve family in §4.5, pp. 60–61 of *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS 111 (2010). The start of §6.1, p. 104, varies
the marking to describe an open inside $\mathcal A^\heartsuit$. The
comparison below follows from the image description and allows the ground
scheme to change before choosing a marking. The source is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## Comparing the families

Write $f$ for the underlying map $A\to A_0$ and $p$ for the projection
$C_0\times_{X_0}X\to C_0$. The family map $t$ factors as

$$
A\times_B X \xrightarrow{\sim} A\times_{B_0}X_0
  \longrightarrow A_0\times_{B_0}X_0.
$$

In `changedParameter_compares`, `WeilRestrictionBaseChange.testIso_hom_fst`
shows that the isomorphism respects both projections to $A$. Its square
over the identity is cartesian. Pasting with `family_isPullback` for the
second arrow gives a cartesian square over $f$. The new parameter $a$ is
the transpose of $a_0\circ t$ under the pullback adjunction for $q$.
Applying the inverse equivalence and taking underlying maps recovers
$p\circ a=a_0\circ t$.

## Passing to the open subschemes

`ComparesParameters.genericallyRegular_eq` works for any such comparison.
If $V_0=a_0^{-1}(\mathrm{rs}_0)$, the equation of parameters identifies
$a^{-1}(p^{-1}(\mathrm{rs}_0))$ with $t^{-1}(V_0)$. For the family
projections $\pi$ and $\pi_0$, `Scheme.image_preimage_eq_of_isPullback`
then gives

$$
\pi(t^{-1}(V_0))=f^{-1}(\pi_0(V_0)).
$$

Smoothness makes both images open. Thus the new generically regular base
is the inverse image of $U_0=\pi_0(V_0)$. This argument only tests whether
a fibre meets the regular open.

After rewriting by this equality, `isPullback_morphismRestrict` supplies
the cartesian square for the restriction $r:f^{-1}(U_0)\to U_0$ of $f$.
Any other map giving such a square agrees with $r$ after composition with
$U_0\hookrightarrow A_0$, hence agrees with $r$ by monicity. Finally,
when the parameter square over $b:B\to B_0$ is cartesian, pasting it below
the restriction square exhibits $r$ as the base change of $b$ along
$U_0\to B_0$. `MorphismProperty.of_isPullback` transfers integrality and
surjectivity separately from $b$ to $r$.
