# The infinitesimal character of a regular parameter of \(U(n-1,1)\)

Let \(\mathfrak g=\mathfrak u(n-1,1)\) be the Lie algebra of
`clozelNoncompactZero n` and \(\mathfrak t\) = `clozelCartan n` its diagonal
compact Cartan subalgebra. A form on \(\mathfrak t\) is `cartanForm ν` for
\(\nu\in\mathbb C^n\). The predicate `IsInfinitesimalCharacterOfParameter`
(module `DiscreteSeriesParameter`) describes the infinitesimal character
\(\chi\) of a parameter \(\lambda\) on a compact Cartan subalgebra: a nonzero
vector \(w\) of a module of \(\mathfrak g_{\mathbb C}\) is killed by the root
vectors of a given set \(\Delta\) of roots, \(\mathfrak t\) acts on it by
\(\lambda-\rho_\Delta\), and \(Z(\mathfrak g_{\mathbb C})\) acts on it by
\(\chi\). This module computes \(\chi\) for \(\lambda\) = `cartanForm ν`,
with \(\Delta\) the roots pairing positively with \(\lambda\), through the
isomorphism \(\mathfrak g_{\mathbb C}\cong\mathfrak{gl}_n(\mathbb C)\). In
these coordinates \(\chi\) is the lower Verma character
`VermaShifted.character` (module `LowerVermaShiftedCharacter`) of
\(\nu-\rho\), with the coordinates ordered by increasing real part. The
module then decides when this character is the one attached to a dominant
weight \(\mathrm{wt}\): exactly when \(\nu\) is a reordering of
\(\mathrm{wt}+\rho\).

This is the computation behind the statement that the discrete series with
Harish-Chandra parameter \(\lambda\) has infinitesimal character
\(\chi_\lambda\), the image of \(\lambda\) under the Harish-Chandra
isomorphism (Knapp 1986, *Representation Theory of Semisimple Groups*,
§VIII.5, Lemma 8.17 and Theorem 8.18, printed pp. 219–221), made explicit
for \(\mathfrak{gl}_n\).

## A reordered lower Verma character

- `VermaShifted.character_action_perm`: let \(A\) be an algebra map from
  \(U(\mathfrak{gl}_n(\mathbb C))\) to the endomorphisms of a complex vector
  space, \(\pi\) a permutation and \(v\) a vector killed by the matrix units
  \(E_{\pi p,\pi q}\) with \(q<p\), on which \(E_{\pi p,\pi p}\) acts by
  \(\lambda_p\). Then every central \(z\) acts on \(v\) by
  `character n lam z`. The proof applies `character_action` (the case
  \(\pi=1\)) to \(A\) composed with conjugation by the permutation matrix
  of \(\pi\), which fixes the centre (`envMap_conjLieB_permUnit`, module
  `RightVermaCharacter`).

## Root spaces and half sums on the compact part

The predicate `IsInfinitesimalCharacterOfParameter` works with forms on
\(\mathfrak t\cap\mathfrak k\), reached through `compactPartInclusion`.

- `rho_image_comp`: for a surjective linear map \(f\) and a finite set \(P\)
  of forms, the half sum `RealReductiveGroup.rho` of the forms
  \(\beta\circ f\), \(\beta\in P\), is \(\rho_P\circ f\). Composition with
  \(f\) is injective on forms, so the sum over the image is a sum over
  \(P\).
- `RealReductiveGroup.mem_rootSpace_compactPart`: a root vector of
  \(\alpha\) on \(\mathfrak h\) is a root vector of the restriction of
  \(\alpha\) to \(\mathfrak h\cap\mathfrak k\).
- `RealReductiveGroup.compactPartInclusion_surjective` and
  `RealReductiveGroup.rho_image_compactPartInclusion`: for
  \(\mathfrak h\subseteq\mathfrak k\) the inclusion
  \(\mathfrak h\cap\mathfrak k\to\mathfrak h\) is surjective, so the half
  sum of the restricted forms is the restriction of the half sum.

## \(M_n(\mathbb C)\) as the complexified Lie algebra

- `unitMatrixLieEquiv`: \(M_n(\mathbb C)\cong(\mathrm{Unit}\to
  M_n(\mathbb C))\) as complex Lie algebras.
- `clozelMatrixLieEquiv`: \(M_n(\mathbb C)\cong\mathbb C\otimes_{\mathbb R}
  \mathfrak g\), the inverse of `clozelComplexLieEquiv` (module
  `ClozelNoncompactUnitaryComplexification`) read on \(M_n(\mathbb C)\);
  `clozelComplexLieEquiv_clozelMatrixLieEquiv` records that it sends \(X\)
  back to the constant family \(X\).
- `clozelCenterEquiv`, `coe_clozelCenterEquiv`: the induced isomorphism
  \(Z(\mathfrak{gl}_n(\mathbb C))\cong Z(\mathfrak g_{\mathbb C})\) of the
  centres of the enveloping algebras, given by the enveloping map of
  `clozelMatrixLieEquiv`.
- `clozelMatrixLieEquiv_single_mem_rootSpace`: the matrix unit \(E_{pq}\) is
  a root vector of `rootForm p q`, the root \(X\mapsto X_{pp}-X_{qq}\)
  (module `ClozelNoncompactUnitaryRoots`).
- `neg_I_smul_clozelDiag_single`, `clozelMatrixLieEquiv_single_self`:
  \(E_{jj}=(-i)\otimes\operatorname{diag}(i e_j)\), where
  \(\operatorname{diag}(i e_j)\) is `clozelCartanElem (Pi.single j 1)`.
- `lift_comp_map_clozelMatrixLieEquiv`: for a representation \(\rho\) of
  \(\mathfrak g_{\mathbb C}\), the lift of \(\rho\) to the enveloping algebra
  composed with the enveloping map of `clozelMatrixLieEquiv` is the lift of
  \(\rho\circ\) `clozelMatrixLieEquiv`. Both are algebra maps agreeing on
  generators.
- `clozelMatrixLieEquiv_single_self_apply`: if every \(X\in\mathfrak
  t\cap\mathfrak k\) acts on \(w\) by the value at \(X\) of the
  restriction of `cartanForm ν` \(-\) `cartanForm (rhoCoeff ν)`, then \(E_{jj}\) acts on \(w\) by
  \(\nu_j-\)`rhoCoeff ν j`. Indeed `cartanForm μ` takes the value
  \(i\mu_j\) on \(\operatorname{diag}(i e_j)\), and \((-i)\cdot i=1\).

## The infinitesimal character

- `infinitesimalCharacter_cartanForm`: let \(\tau\) be a permutation such
  that the real parts of \(\nu\circ\tau\) increase strictly, and let
  \(\chi\) satisfy `IsInfinitesimalCharacterOfParameter` for \(\mathfrak t\),
  the restrictions to \(\mathfrak t\cap\mathfrak k\) of the roots
  `positiveRootsOfForm (clozelCartan n) (cartanForm ν)` pairing positively
  with `cartanForm ν`, the restriction of `cartanForm ν`, and split part
  \(0\). Then for every \(z\in Z(\mathfrak{gl}_n(\mathbb C))\),
  \[
    \chi(\texttt{clozelCenterEquiv}\ z)
      =\texttt{VermaShifted.character}\ n\ \bigl(p\mapsto
        \nu_{\tau p}-\texttt{rhoCoeff}\ \nu\ (\tau p)\bigr)\ z .
  \]
  Proof: take the module \(W\), the representation \(\rho\) and the vector
  \(w\) of the definition. By `rho_image_compactPartInclusion` and
  `rho_positiveRootsOfForm_cartanForm` the half sum is the restriction of
  `cartanForm (rhoCoeff ν)`. Let \(A\) be the lift of
  \(\rho\circ\) `clozelMatrixLieEquiv` to \(U(\mathfrak{gl}_n(\mathbb C))\).
  The roots pairing positively are the `rootForm p q` with
  \(\operatorname{Re}\nu_q<\operatorname{Re}\nu_p\)
  (`positiveRootsOfForm_cartanForm`). For \(q<p\) the root
  `rootForm (τ p) (τ q)` is one of them, so \(E_{\tau p,\tau q}\) kills
  \(w\). By `clozelMatrixLieEquiv_single_self_apply`, \(E_{\tau p,\tau p}\)
  acts by \(\nu_{\tau p}-\)`rhoCoeff ν (τ p)`. Then
  `VermaShifted.character_action_perm` gives the action of \(z\) on \(w\)
  through \(A\). By `lift_comp_map_clozelMatrixLieEquiv` this is the action
  of `clozelCenterEquiv z` through the lift of \(\rho\), which is
  \(\chi(\texttt{clozelCenterEquiv}\ z)\,w\). Since \(w\neq0\) the scalars
  agree.

## The parameter of a highest weight

- `weightParameter wt`: for an integral weight \(\mathrm{wt}\in\mathbb Z^n\),
  the parameter \(j\mapsto\mathrm{wt}_j+\tfrac{n-1}2-j\), that is
  \(\mathrm{wt}+\rho\) for the half sum
  \(\rho=(\tfrac{n-1}2,\tfrac{n-3}2,\dots,-\tfrac{n-1}2)\) of the upper
  triangular roots. `weightParameter_re` gives its real part.
- `weightParameter_re_strictAnti`: for antitone \(\mathrm{wt}\) the real
  parts of \(\mathrm{wt}+\rho\) decrease strictly.
- `weightParameter_sub_rhoCoeff`: for antitone \(\mathrm{wt}\),
  `weightParameter wt j - rhoCoeff (weightParameter wt) j = wt j`, by
  `rhoCoeff_of_strictAnti` (module `ClozelNoncompactUnitaryWeylCount`).
- `rhoCoeff_of_strictMono`: if the real parts of \(\mu\) increase strictly,
  `rhoCoeff μ j` \(=j-\tfrac{n-1}2\). There are \(j\) indices before \(j\)
  and \(n-1-j\) after it (`Fin.card_Iio`, `Fin.card_Ioi`).
- `exists_strictMono_re`: if the real parts of \(\nu\) are pairwise
  distinct, a permutation \(\tau\) with strictly increasing real parts of
  \(\nu\circ\tau\) exists (`Tuple.sort`).
- `perm_eq_rev_of_strictAnti`: if \(f\) decreases strictly and
  \(f\circ\sigma\) increases strictly, then \(\sigma\) is the reversal
  \(p\mapsto n-1-p\) (`Fin.rev`). Both \(p\mapsto\operatorname{rev}(\sigma
  p)\) and the identity are strictly increasing with the same range.
- `character_eq_weight_iff`: let \(\mathrm{wt}\) be antitone and let
  \(\tau\) order \(\nu\) with strictly increasing real parts. The lower
  Verma character of \(p\mapsto\nu_{\tau p}-\)`rhoCoeff ν (τ p)` equals that
  of the reversed weight \(p\mapsto\mathrm{wt}_{n-1-p}\) if and only if
  \(\nu=\)`weightParameter wt` \(\circ\,\pi\) for a permutation \(\pi\).
  By `rhoCoeff_comp` and `rhoCoeff_of_strictMono`, `rhoCoeff ν (τ p)`
  \(=p-\tfrac{n-1}2\). By `character_eq_iff` (module
  `LowerVermaShiftedCharacter`) two lower Verma characters agree exactly
  when their coordinates shifted by \(p\) differ by a permutation. Here
  that says \(\nu_{\tau p}+\tfrac{n-1}2=\mathrm{wt}_k+n-1-k\) with
  \(k=\operatorname{rev}(\sigma p)\), that is
  \(\nu_{\tau p}=\)`weightParameter wt k`. Conversely, if \(\nu\) is a
  reordering of \(\mathrm{wt}+\rho\), then `perm_eq_rev_of_strictAnti`
  identifies the reordering with the reversal, and
  `weightParameter_sub_rhoCoeff` gives the coordinates of the reversed
  weight.

## Sources

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview
  Based on Examples*, Princeton University Press, 1986, §VIII.5, Lemma 8.17,
  (8.24)–(8.25) and Theorem 8.18, printed pp. 219–221: the infinitesimal
  character attached to a Harish-Chandra parameter.
- The lower Verma characters, `character_action` and their comparison
  `character_eq_iff` are in the module `LowerVermaShiftedCharacter`; the
  roots of \(\mathfrak t\) and `rhoCoeff` are in the module
  `ClozelNoncompactUnitaryRoots`.
