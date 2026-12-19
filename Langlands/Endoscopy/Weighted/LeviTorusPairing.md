# The pairing of fixed characters with the space of a Levi torus

This file is linear algebra for the tori `LeviTorus Rr m δ θ` of
`Langlands.Endoscopy.Weighted.CentralizerRealization`. Such a torus \(A\),
with `f : A → A₀` and `fM : A → M`, is the torus \(A_{\tilde M}\) of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.3: the space \(\mathfrak a_{\tilde M}\) of that section is
\(X_*(A)\otimes\mathbb R\), and the \(\theta\)-fixed rational characters of
\(M\) pair with it through restriction to \(A\). The file builds this
pairing on the realized space `Rr.subtorusSpace V.f` of `E`, proves that it
is the pairing that `RealizesPairing` asks for and that it separates points,
and gives a real-linear section: every additive function on the characters
of \(M\) is, on the \(\theta\)-fixed ones, the pairing with one point of the
space. The source uses these facts without comment; the proofs here are the
standard ones from the duality of characters and cocharacters of a split
torus.

## The real cocharacter space of the torus

In namespace `LeviTorus`, for `V : LeviTorus Rr m δ θ`:

- `cocharacterMap` is composition with `f` on cocharacters,
  \(X_*(A)\to X_*(A_0)\), \(\nu\mapsto\nu\circ f\), as a \(\mathbb Z\)-linear
  map.
- `realMap` is the real map \(\mathbb R\otimes X_*(A)\to E\) obtained from
  `cocharacterMap` by base change, followed by the realization
  `Rr.equiv` of \(\mathbb R\otimes X_*(A_0)\) as `Rr.space`. On a pure
  tensor it is `realMap_tmul`: \(r\otimes\nu\mapsto r\cdot\)
  `Rr.vector (ν ≫ V.f)`.
- `range_realMap`: its range is `Rr.subtorusSpace V.f`.
- `latticePairing_restrict_congr`: the pairing of the restriction
  \(\chi\circ f_M\) of a character \(\chi\) of \(M\) with a cocharacter
  \(\nu\) of \(A\) depends only on \(\nu\circ f\). The proof uses that
  `fM ≫ m = f ≫ i` (`inLevi`) and that `m` is a monomorphism (the first
  part of `centralizer`).
- `cocharacterMap_injective`: if \(\nu\circ f=0\), then by the previous
  point every restricted \(\theta\)-fixed character pairs to zero with
  \(\nu\); since these restrictions have finite index in \(X^*(A)\)
  (`finiteIndex`), every character of \(A\) does, and \(\nu=0\) by the
  perfect pairing of the split torus \(A\)
  (`IsSplitTorus.isPerfPair_latticePairing`).
- `realMap_injective`: base change to \(\mathbb R\) keeps injectivity
  because \(\mathbb R\) is flat over \(\mathbb Z\).
- `realEquiv` is the resulting real linear isomorphism
  \(\mathbb R\otimes X_*(A)\cong\) `Rr.subtorusSpace V.f`, with
  `realEquiv_one_tmul` sending \(1\otimes\nu\) to `Rr.vector (ν ≫ V.f)`.

## Characters of a split torus as functionals

For a commutative group scheme `A` and a character \(\psi\) of it,
`charFunctional A ψ` is the real-linear map
\(\mathbb R\otimes X_*(A)\to\mathbb R\), \(r\otimes\nu\mapsto
r\langle\psi,\nu\rangle\) (`charFunctional_tmul`). It is additive in
\(\psi\) (`charFunctional_add`) and commutes with integer and natural
multiples (`charFunctional_zsmul`, `charFunctional_nsmul`).

`exists_dualBases`: for a split torus `A`, there are a finite index type
`J`, a basis \((\psi_j)\) of \(X^*(A)\) and a basis \((\nu_j)\) of
\(X_*(A)\) with \(\langle\psi_j,\nu_k\rangle=\delta_{jk}\), and every
character satisfies \(\psi=\sum_j\langle\psi,\nu_j\rangle\psi_j\). The
cocharacter basis is the dual basis of a chosen basis of the free module
\(X^*(A)\), carried along the isomorphism \(X_*(A)\cong X^*(A)^\vee\) of
the perfect pairing.

`eq_zero_of_charFunctional`: for a split torus, an element of
\(\mathbb R\otimes X_*(A)\) on which every `charFunctional` vanishes is
zero. The functionals of the basis \((\psi_j)\) are the coordinate
functions of the real basis \((1\otimes\nu_j)\).

## Fixed characters

- `fixedCharacterSubgroup M θ` is the additive subgroup of the rational
  characters \(\chi\) of `M` with \(\chi(\theta x)=\chi(x)\) for every
  rational point \(x\). `mem_fixedCharacterSubgroup` says that the value of
  every element of `fixedCharacters M θ` lies in it.
- `restrictCharacterHom f` is restriction along `f : A → M`,
  \(\chi\mapsto\chi\circ f\), as an additive map from the rational
  characters of `M` to \(X^*(A)\); `restrictCharacterHom_apply` identifies
  it with `restrictCharacter f`.

## The pairing

In namespace `LeviTorus`, for `V : LeviTorus Rr m δ θ` with `E` finite
dimensional:

- `pair χ`, for a \(\theta\)-fixed character \(\chi\) of `M`, is the
  continuous linear functional on `Rr.subtorusSpace V.f` given by
  `charFunctional` of \(\chi\circ f_M\) after `realEquiv.symm`
  (`pair_apply`).
- `realizesPairing`: `Rr.RealizesPairing V.f V.fM V.pair`, that is,
  `pair χ` takes the value \(\langle\chi\circ f_M,\nu\rangle\) at the
  vector of \(\nu\circ f\), for every cocharacter \(\nu\) of \(A\).
- `pair_separates`: two points of `Rr.subtorusSpace V.f` at which every
  `pair χ` takes the same value are equal. A multiple \(n\psi\), \(n>0\), of
  each character \(\psi\) of \(A\) is a restricted fixed character
  (`finiteIndex`), so `eq_zero_of_charFunctional` applies.
- `exists_project`: there is a real-linear map `project` from the additive
  functions \(h\) on the rational characters of \(M\) to
  `Rr.subtorusSpace V.f` with `pair χ (project h) = h χ` for every
  \(\theta\)-fixed \(\chi\). With the dual bases \((\psi_j)\), \((\nu_j)\)
  of \(A\) and fixed characters \(\chi_j\) with
  \(\chi_j\circ f_M=n_j\psi_j\), \(n_j>0\), the point is the image of
  \(\sum_j (h(\chi_j)/n_j)\,(1\otimes\nu_j)\). To check the value at a
  fixed \(\chi\), write \(a_j=\langle\chi\circ f_M,\nu_j\rangle\) and
  \(N=\prod_j n_j\), \(N_j=N/n_j\). The fixed characters
  \(\sum_j a_jN_j\chi_j\) and \(N\chi\) have the same restriction to \(A\),
  so they are equal by `injective`, and applying \(h\) gives the identity.
- `project` is the map so chosen, and `pair_project` its defining property.

By `pair_separates`, `project h` is the only point of the space with this
property; the file does not state this uniqueness as a separate theorem.
