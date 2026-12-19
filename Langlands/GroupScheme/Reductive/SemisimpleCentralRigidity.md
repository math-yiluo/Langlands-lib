# Rigidity of homomorphisms from semisimple groups through central kernels

Module `Langlands.GroupScheme.Reductive.SemisimpleCentralRigidity`.

## Mathematical content

Let `S` be a scheme, `C` a reductive group scheme over `S` whose geometric fibres
are semisimple, and `q : H ⟶ G` a homomorphism of group schemes over `S` whose full
scheme-theoretic kernel `kernelι q` is central in `H`. If two homomorphisms
`a b : C ⟶ H` satisfy `a ≫ q = b ≫ q`, then `a = b`.

This is the rigidity step behind the uniqueness of simply connected central covers
over a general base (B. Conrad, *Reductive group schemes*, 2014, Exercise 6.5.2):
for each point `x` of `C`, the points `a(x)` and `b(x)` differ by a point of the
central kernel, so `x ↦ a(x) b(x)⁻¹` is a homomorphism into a central subgroup and
vanishes on commutators. Since `C` has semisimple fibres, every point of `C` is
fppf-locally a product of commutators, so `a` and `b` agree.

## Declarations

- `eq_of_comp_eq_of_locallyCommutator`: the abstract form. It assumes only that
  every `T`-point of `C` (for `T` over `S`) is fppf-locally a product of
  commutators (`RelativeDerived.LocallyCommutator`), and concludes `a = b` from
  `a ≫ q = b ≫ q` when `kernelι q` is central.
- `eq_of_comp_eq_of_isCentral_kernelι`: the reductive form. Hypotheses: `C`
  reductive with semisimple geometric fibres; `q : H ⟶ G` with central
  `kernelι q`; `a ≫ q = b ≫ q`. Conclusion: `a = b`.
- `iso_ext_of_isCentral_kernelι`: for `C` as above and `π' : C' ⟶ G` with central
  kernel, two isomorphisms `e₁ e₂ : C ≅ C'` with `e₁.hom ≫ π' = e₂.hom ≫ π'` are
  equal. In particular an isomorphism of central covers over `G` is unique.

## Implemented proof

For `eq_of_comp_eq_of_locallyCommutator`, by `hom_ext_points` it suffices to show
`x ≫ a = x ≫ b` for every point `x : T ⟶ C.X`. The hypothesis gives an fppf cover
`𝒰` of `T` on whose pieces `x` restricts to a product of commutators, and
`RelativeDerived.fppfCover_hom_ext` reduces the claim to each piece `U`. On
`U`-points, `a` and `b` give group homomorphisms `F, F'`. For each `y`,
`F y * (F' y)⁻¹` composes with `q` to `1`, so by `mem_range_kernelι_iff` it lies
in the image of `kernelι q`, and centrality of the kernel puts it in the centre
of the group of `U`-points of `H`. The lemma
`SL2CentralExtension.eq_on_commutator_of_centralDifference` then shows that `F`
and `F'` agree on products of commutators, in particular on the restriction of
`x`.

`eq_of_comp_eq_of_isCentral_kernelι` applies this with the local commutator
property supplied by `relativeSemisimpleFppfPerfect`, which holds for reductive
group schemes with semisimple geometric fibres. `iso_ext_of_isCentral_kernelι`
follows by `Iso.ext`.
