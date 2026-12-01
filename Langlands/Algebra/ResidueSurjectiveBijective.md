# Bijectivity of maps of free modules from information after reduction

- `bijective_of_surjective_of_finrank_eq`: over a nontrivial commutative ring, a
  surjective linear map between free modules of the same finite rank is
  bijective. Composing with an isomorphism of the target onto the source gives a
  surjective endomorphism of a finite module. Such an endomorphism is injective
  by the Orzech property (`OrzechProperty.injective_of_surjective_endomorphism`).

The remaining results are over a local ring \(R\) with a maximal ideal \(I\) and
residue field \(k=R/I\).

- `surjective_of_baseChange_surjective`: a linear map \(\Psi\colon M\to N\) with
  \(N\) finite is surjective when \(k\otimes\Psi\) is surjective. Every element
  of \(k\otimes M\) has the form \(1\otimes m\)
  (`quotientTensor_unit_surjective`), and the kernel of \(N\to k\otimes N\) is
  \(IN\) (`LinearMap.ker_tensorProductMk`). Hence \(\Psi\) is surjective modulo
  \(IN\), and Nakayama's lemma (`LinearMap.surjective_of_surjective_comp_mkQ`,
  with \(I\) inside the Jacobson radical) concludes.

In the next three results \(M\) and \(N\) are free modules of the same finite
rank and \(\Psi\colon M\to N\) is linear.

- `bijective_of_reduction_surjective`: let \(E\) be a \(k\)-vector space of
  dimension \(\operatorname{rank}N\) and let \(\operatorname{red}\colon N\to E\)
  be linear. If every vector of \(E\) is \(\operatorname{red}(\Psi m)\) for some
  \(m\), then \(\Psi\) is bijective.
  - Proof. The composite \(k\otimes M\to E\) of \(k\otimes\Psi\) with the induced
    map of red is surjective between spaces of equal dimension, hence injective.
  - So \(k\otimes\Psi\) is injective, hence surjective.
  - The previous item makes \(\Psi\) surjective, and the first item makes it
    bijective.
- `bijective_of_reduction_injective`: if \(\Psi x\in IN\) implies \(x\in IM\), then
  \(\Psi\) is bijective. The hypothesis says that \(k\otimes\Psi\) is injective,
  hence surjective by dimension, and the same two steps conclude.
- `bijective_of_reduction_surjective_of_addHom`: the same as
  `bijective_of_reduction_surjective` for an additive red with
  \(\operatorname{red}(rn)=\bar r\,\operatorname{red}(n)\). Such a map is linear
  for the \(R\)-module structure on \(E\) obtained by restriction of scalars.
