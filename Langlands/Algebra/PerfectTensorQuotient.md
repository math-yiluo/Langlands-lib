# Perfect tensors after extension of scalars to a quotient ring

Let \(I\) be an ideal of a commutative ring \(R\) and \(S=R/I\). Let
\(e\colon S\otimes_RM\cong M'\) and \(f\colon S\otimes_RN\cong N'\) be
identifications with \(S\)-modules, as used by `extendPairingTensor` and
`extendFunctional`.

- `exists_eq_extend`: every element of \(M'\) is \(e(1\otimes x)\) for some
  \(x\in M\). Every element of \(S\otimes_RM\) has this form
  (`IdealTensorRelation.exists_eq_one_tmul`).
- `exists_extendFunctional_eq`: for projective \(M\), every \(S\)-linear functional
  \(\varphi'\) on \(M'\) is `extendFunctional e φ` for some \(R\)-linear
  \(\varphi\). The map \(x\mapsto\varphi'(e(1\otimes x))\) is \(R\)-linear into
  \(S\). Lift it through \(R\to S\) (`Module.projective_lifting_property`). The
  two functionals agree on every element by the previous item.
- `extendPairingTensor_bijective`: let \(R\) and \(S\) be nontrivial, and let
  \(M\), \(N\) be finite free of the same rank. If contraction with
  \(t\in M\otimes N\) is bijective, so is contraction with its extension to
  \(M'\otimes_SN'\).
  - Surjectivity: an element \(f(1\otimes n)\) is the contraction of the extension
    of a functional \(\varphi\) with \(C_t\varphi=n\)
    (`tensorContraction_extendPairingTensor`).
  - Both sides are free over \(S\) of the same rank, so a surjection is bijective
    (`bijective_of_surjective_of_finrank_eq`).
