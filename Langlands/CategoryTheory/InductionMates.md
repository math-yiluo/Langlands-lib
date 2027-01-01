# Mates of induction and restriction isomorphisms

In `CategoryTheory.InductionMates`, let $i\dashv r$ and $i'\dashv r'$ be
specified adjunctions from $B$ to $A$ and $B'$ to $A'$, respectively. Take
$H:A'\to A$ and $H_b:B'\to B$ to be equivalences. In ordinary composition
order `mates a a'` is a bijection
$$
  \{\phi:iH_b\simeq Hi'\}\longleftrightarrow
  \{\psi:rH\simeq H_b r'\}.
$$
The mate of $\phi$ is $\psi^{-1}$. In particular, it sends $r'X$ through
$H_b$ before mapping into $rHX$. `mates_inv` and `mates_symm_hom` expose
the two defining maps. The proofs of `mates_counit` and `mates_unit`
specialize `mateEquiv_counit` and `unit_mateEquiv`, then cancel inverse
components. For $\psi$ obtained from $\phi$, the equations are
$$
  H(\epsilon'_X)\,\phi_{r'X}\,i(\psi_X)=\epsilon_{HX},\qquad
  \psi_{i'Y}\,r(\phi_Y)\,\eta_{H_bY}=H_b(\eta'_Y).
$$
The `mates_symm` versions give the same formulas starting at $\psi$.
Thus either comparison fixes the other one for these specific units and
counits. The construction uses `isIso_mateEquiv_of_isEquivalence` from
`WeilConjectures.Mathlib.CategoryTheory.Adjunction.Mates`. For the inverse
construction `unop_mate_op` identifies the opposite mate componentwise
with the inverse correspondence, so the same invertibility theorem applies.

## Four adjunctions

On common categories $A,B$, suppose we also have $b:r'\dashv i$ and
$b':r\dashv i'$. Starting with $\phi$, form $\psi$ by `mates a a'`, then
$\phi'$ by `mates b' b`, then $\psi'$ by `mates a' a`. The last step
`mates b b'` sends $\psi'$ to another map $iH_b\simeq Hi'$.
`rotation` follows this map by $\phi^{-1}$, giving an automorphism of
$iH_b$. `rotation_eq_refl_iff` cancels $\phi^{-1}$ and uses bijectivity
of the last step. Thus this automorphism is trivial exactly when $\psi'$
coincides with the direct inverse mate of $\phi$ for $b,b'$. The result
retains the possible discrepancy for independently chosen adjunctions.

## Origin

These are internal categorical constructions from Mathlib's
`CategoryTheory.mateEquiv`. The naming of the four adjunctions comes from
Bernstein, *Second adjointness for representations of reductive p-adic
groups*, §0.1, p. 1, Main theorem (literature `bernstein-1987-second-adjointness`,
SHA-256 `03ce91362900d4832bfeac2ee2448f6c0e193b5deebd301f35c25c5f2542f863`).
With $i=i_P$ and $i'=i_{P^-}$, one takes $r=r_{P^-}$ and $r'=r_P$.
The directions of the comparison maps agree with Cheng and Kaletha,
*The Aubert and Bernstein involutions for disconnected groups*,
§2.6 before the uniqueness propositions and §3.8, proof of Proposition 3.8.3
(literature `cheng-kaletha-2607-10660-v1`, `2607.10660.tex`,
SHA-256 `fc746ea76fb5e30e7379ddaf477663d87598b16d8b6e2e133bb7a05296175f22`,
labels `pro:dguniq` and `pro:dhctr`). The four-step comparison here is an
independent test. It neither assumes a natural square nor asserts that
compatibility with adjunctions alone lifts an isomorphism of functors.
