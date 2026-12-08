# Proof of the constant-extension statement for tame local Fourier stalks

Module `Langlands.Correspondence.Laumon.TameLocalFourierConstantExtensionProof`, namespace
`Langlands.Henniart.Laumon`. It imports
`Langlands.Correspondence.Laumon.LocalFourierStalkConstantExtension` (the comparison of local
Fourier stalks) and `Langlands.Correspondence.Laumon.EndWildInertiaBaseChange` (wild inertia
under a finite extension of the constants).

`tameLocalFourierConstantExtension` proves `TameLocalFourierConstantExtensionStatement` of
`LocalTameFourierReduction`. This is the constant-extension step of Laumon (1987), (2.5.2),
p. 165, in the form used by the reduction of the tame local Fourier theorem to lines. Let
`k → k₁` be an extension of finite fields, `ℓ` a prime different from both characteristics, `ψ`
a nontrivial character of `k`, `φ` a phase, `S` a local Fourier system over `k` and `V` a tame
lisse sheaf on the punctured source trait over `k`. The statement has two parts.

1. Restriction `endConstantExtensionRes k k₁`, along the fixed embedding `endClosureMap k k₁` of
   separable generic closures, maps the wild inertia `W[k₁]` onto `W[k]`.
2. Some local Fourier system `S₁` over `k₁` makes the degree-one local Fourier stalk over `k₁`
   of the pulled-back input, for the character `ψ ∘ Tr_{k₁/k}`, equivariantly isomorphic to
   the stalk over `k` with the action restricted along `endConstantExtensionRes k k₁`.

## Declarations

- `surjOn_endConstantExtensionRes_endWildInertia`: the first part. The theorem
  `endWildInertiaBaseChange` says that the image of `W[k₁]` under restriction along any
  embedding of separable generic closures compatible with `endFieldMap k k₁` is `W[k]`. It is
  applied to `endClosureMap k k₁`, which is compatible by `sepClosureMap_algebraMap`, and the
  surjectivity follows from `Subgroup.mem_map`.
- `tameLocalFourierConstantExtension`: the statement. The second part is
  `exists_localFourierStalk_constantExtension` of `LocalFourierStalkConstantExtension`. That
  theorem holds for every lisse input and every character, so the hypotheses that `V` is tame
  and that `ψ` is nontrivial are not used.
