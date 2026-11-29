# Left invariance of intertwining integrals under the rational target parabolic

`IsIwasawaCompact.intertwiningIntegral_rational_mul`. Let `G` be an affine group scheme locally of
finite type over a number field `F`, `p : P → G` a closed immersion with `P` affine, and
`q : Q → G`, `l : M → P`, `iU : U → P`, `l' : M' → Q`, `iV : V → Q` homomorphisms with `V` affine and
`iV ≫ q` a closed immersion. Assume:

- `K` has Iwasawa coverage for `P` (`IsIwasawaCompact p K`: `K` is compact and
  `P(𝔸) K = G(𝔸)`);
- `l` is a rational Levi subgroup of `P` (`IsRationalLeviSubgroup l`), and `iU`, `iV` are geometric
  unipotent radicals (`LeviSubgroup.IsGeometricUnipotentRadical`);
- the multiplication `subgroupMultiplication l' iV : M' × V → Q` is an isomorphism;
- `(w, c)` is a Weyl conjugation (`IsWeylConjugation p l q l' w c`);
- `φ` is left invariant under `parabolicQuotientSubgroup F p iU l`, the subgroup `U(𝔸)M(F)`.

Then for every parameter `λ` of `P`, every `γ₀ ∈ rationalImage F q` and every `g`, the intertwining
integral `I(g) = hK.intertwiningIntegral iU (iV ≫ q) w φ λ g` satisfies `I(γ₀ g) = I(g)`.

## Proof

By `exists_rationalImage_levi_mul_radical`, `γ₀ = m v` with `m` in the rational image of `l' ≫ q`
and `v` in the rational image of `iV ≫ q`. The Library theorem
`IsIwasawaCompact.intertwiningIntegral_levi_rational_mul` removes `m`, and
`IsIwasawaCompact.intertwiningIntegral_radical_mul` removes `v`, which is an adelic point of the
image of `iV ≫ q`; the latter uses that `V` is smooth, connected and unipotent, that `U` is
unipotent, and that `φ` is left invariant under the image of `U(𝔸)`, a subgroup of `U(𝔸)M(F)`.
