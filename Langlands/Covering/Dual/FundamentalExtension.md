# The fundamental extension \(E_1+E_2\) and the L-group extension

Gan and Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), §5.2, pp. 213–215, describe Weissman's
L-group of a cover in three steps: an extension \(E=E_1+E_2\) of
\(F^\times/F^{\times n}\) by the centre \(Z(\overline G^\vee)\) of the dual
group is formed as a Baer sum, it is pushed out along
\(Z(\overline G^\vee)\to\overline G^\vee\), and the result is pulled back along
\(W_F\to F^\times/F^{\times n}\). This module carries out the three steps for
abstract inputs: first-twist data `D : FirstTwistData A L`
([the first twist](FirstTwist.md)), an abelian extension of \(L/M\) by \(A\)
([the second twist](SecondTwist.md)), and arbitrary homomorphisms in place of
the two maps. No field, cover, dual group or Weil group occurs in it.

## Pushing out and pulling back

Let \(1\to Z\to E\to A\to 1\) be a central extension `S` of groups, with
centrality `hS`, let `ζ` be a homomorphism from \(Z\) to the centre of a
group \(G\) and let `ρ : W →* A` be a homomorphism.

- `PushoutPullback S hS ζ ρ` is the group of pairs \((x,w)\) of a point \(x\)
  of the pushout of \(E\) along \(\zeta\) (`CentralPushout`) and \(w\in W\)
  with the same image in \(A\).
- `pushoutPullbackExtension S hS ζ ρ` is the resulting extension
  \(1\to G\to\) `PushoutPullback S hS ζ ρ` \(\to W\to 1\): the pullback
  along \(\rho\) of the pushout extension `centralPushoutExtension S hS ζ`.
- `pushoutPullbackKerSplitting S hS ζ ρ` is the homomorphism
  \(w\mapsto(1,w)\) from the kernel of \(\rho\); it is a section of the
  projection over that kernel
  (`pushoutPullbackExtension_rightHom_kerSplitting`). In the source this is
  the canonical splitting of the L-group over
  \(W_{F,n}=\operatorname{Ker}(W_F\to F^\times/F^{\times n})\).
- `pushoutPullbackOfPullback S hS ζ ρ` is the canonical map from the
  pullback of \(E\) along \(\rho\); it lies over \(W\)
  (`pushoutPullbackExtension_rightHom_ofPullback`) and restricts on \(Z\) to
  \(\zeta\) followed by the inclusion of \(G\)
  (`pushoutPullbackOfPullback_inl`).
- `pushoutPullbackSplitting S hS ζ ρ s` is the splitting
  \(w\mapsto(s(\rho(w)),w)\) induced by a splitting \(s\) of `S`; on the
  kernel of \(\rho\) it is the canonical one (`pushoutPullbackSplitting_ker`).

## The fundamental extension

Let `D : FirstTwistData A L`, with degree \(n\), quadratic form \(Q\),
submodule \(M\) and pairing \(h\), and let `S` be an extension
\(1\to A\to E\to L/M\to 1\) of commutative groups. Write
\(Z=\operatorname{Hom}(L/M,\mathbb C^\times)\) (`D.Character`).

- `D.firstTwist` is \(E_1\): the cocycle extension `D.Extension` of \(A\) by
  \(Z\) with cocycle \(c_1(a,b)(y)=h(a,b)^{Q(y)}\), as a `GroupExtension`. It
  is central (`D.firstTwist_central`).
- `D.secondTwist S` is \(E_2\): the extension `secondTwistOfPairing S D.pairing`
  of \(A\) by \(Z\), whose points are the pairs \((a,\chi)\) of \(a\in A\) and
  a character \(\chi\) of \(E\) with \(\chi(i(b))=h(b,a)\) for all \(b\in A\).
  Its group is a subgroup of the commutative group
  \(A\times\operatorname{Hom}(E,\mathbb C^\times)\), so the extension is
  central (`D.secondTwist_central`).
- `D.Fundamental S` and `D.fundamentalExtension S` are the Baer sum
  \(E_1+E_2\) (`BaerSum`, `baerSumExtension`) and its extension of \(A\) by
  \(Z\), which is central (`D.fundamentalExtension_central`).
- `D.fundamentalMk S e a χ he hχ` is the class of the pair of \(e\in E_1\) over
  \(a\) and \((a,\chi)\in E_2\). Every point is such a class
  (`D.fundamentalMk_surjective`), classes multiply coordinatewise
  (`D.fundamentalMk_mul`), the projection of the class is \(a\)
  (`D.fundamentalExtension_rightHom_mk`), and the inclusion of \(\psi\in Z\) is
  the class of \(\psi\in E_1\) and \((1,1)\) (`D.fundamentalExtension_inl`).
- `D.fundamentalMk_inclusion_mul`: for \(\psi\in Z\) the classes
  \([\psi e,(a,\chi)]\) and \([e,(a,(\psi\circ p)\chi)]\) are equal, where
  \(p\colon E\to L/M\) is the projection of `S`. This is the defining relation
  of the Baer sum.
- `D.fundamental_commute`: if \(h(b,a)=h(a,b)^{-1}\) for all \(a,b\), any two
  points of the fundamental extension commute, because \(E_1\) is then
  commutative (`D.extensionCommGroup`) and \(E_2\) always is.

## Splittings

`D.fundamentalSplitting S χ hχ hmul` is the splitting

\[
a\longmapsto[(1,a),(a,\tilde\chi_a)]
\]

of the fundamental extension attached to a family of characters
\(\tilde\chi_a\) of \(E\), \(a\in A\), such that \(\tilde\chi_a(i(b))=h(b,a)\)
and

\[
\tilde\chi_{ab}=(c_1(a,b)\circ p)\cdot\tilde\chi_a\,\tilde\chi_b .
\]

Its value is recorded in `D.fundamentalSplitting_apply`. Multiplicativity
follows from `D.sectionMap_mul`, which gives
\((1,a)(1,b)=c_1(a,b)\cdot(1,ab)\) in \(E_1\), and from
`D.fundamentalMk_inclusion_mul`, which moves \(c_1(a,b)\) to the second
coordinate. This is the direction "a family \(\tilde\chi\) gives a splitting"
of the discussion in Gan–Gao §6.1, pp. 218–219, where the condition is written
\(\tilde\chi_a\tilde\chi_b=\tilde\chi_{ab}\cdot(a,b)_n^{Q(y)}\); the two
conditions agree because \(c_1(a,b)^2=1\) (`D.c₁_sq`). The module does not
prove that every splitting arises in this way.

## The L-group extension

For a homomorphism `ζ` from \(Z\) to the centre of a group \(G\) and a
homomorphism `ρ : W →* A`, `D.lGroupExtension S ζ ρ` is the extension of
\(W\) by \(G\) obtained from the fundamental extension by
`pushoutPullbackExtension`, and `D.lGroupKerSplitting S ζ ρ` is its canonical
splitting over the kernel of \(\rho\).
