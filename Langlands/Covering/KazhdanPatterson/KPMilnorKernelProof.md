# Matsumoto's kernel theorem for SL_{r+3} over an infinite field

The theorem `Langlands.KazhdanPatterson.kpMilnorKernel` proves
`Langlands.KazhdanPatterson.KPMilnorKernelStatement`. For every infinite field \(F\) and every
\(r\), the kernel of `typeASteinbergProjection (r + 2) F` is central, and there is a
multiplicative equivalence from `MilnorK2 F` onto it sending each symbol \(\{a, b\}\) to the
torus defect \(h_\alpha(a) h_\alpha(b) h_\alpha(ab)^{-1}\) at every simple root \(\alpha\).

## The proof

Let \(\mathrm{St}\) be the Steinberg group of `typeASteinbergData (r + 2)`.

1. *The part given by the relations*
   (`Langlands.Covering.KazhdanPatterson.TypeASteinbergKernel`). The torus defects are central.
   By the presentation theorem `typeAHigherRankSteinbergPresentation`, the kernel is the normal
   closure of the defects, hence central. The defects at all roots coincide, are
   bimultiplicative and satisfy the Steinberg relation, which is transported from
   `typeARankOneMatsumotoKernel`. So \(\{a,b\} \mapsto h_{12}(a)h_{12}(b)h_{12}(ab)^{-1}\) is a
   surjective homomorphism `kernelMap` from `MilnorK2 F` onto the kernel.
   `hasMatsumotoKernel_of_injective` reduces the theorem to the injectivity of `kernelMap`.
   `kernelMap_injective_of` reduces this in turn to a homomorphism \(\Phi\) from \(\mathrm{St}\)
   to a group \(E\) and an injective homomorphism \(\iota\) from `MilnorK2 F` to \(E\) with
   \(\Phi(h_{12}(a)h_{12}(b)h_{12}(ab)^{-1}) = \iota\{a, b\}\).
2. *Matsumoto's extension.* For the universal symbol `c = MilnorK2.symbol F`,
   \(E\) = `MSet.ext c (r + 2)` is the group of permutations of Matsumoto's set commuting with
   the right operations (`Langlands.Covering.KazhdanPatterson.MatsumotoAction`, built on
   `MatsumotoTorus`, `MatsumotoWeylSet`, `MatsumotoMatrices`, `MatsumotoDecomp`, `MatsumotoSet`).
   It maps to \(\mathrm{GL}_{r+3}(F)\) by `psi`, with central kernel `lamP (ofA a)`, \(a \in A\).
3. *The homomorphism.* The root lifts `rootLift c` satisfy the hypotheses of the lifting theorem
   (`MatsumotoLifts.rootLift_liftData`). Since \(F\) is infinite it has an element \(s \ne 0, 1\),
   so `TypeALifting.satisfiesSteinbergRelations` shows that they satisfy the Steinberg relations.
   This defines `MatsumotoKernel.hom : St →* E` by `SteinbergGroup.evaluate`.
4. *The image of the defect* (`MatsumotoKernel.hom_d`). The torus element \(h_{ij}(a)\) maps under
   `psi ∘ hom` to the diagonal matrix with \(a, a^{-1}\) in positions \(i, j\) (`tor_rootGL`,
   from `toGL_rootWeylMatrix_mul_negOne`). Its image in \(E\) is therefore `lamE k` for some
   element `k` of the torus extension with that diagonal part (`tor_rootLift_eq`). By
   `commutator_tor₀₂_tor₀₁`, \(\Phi(d(a, b))^{-1}\) is the ordered commutator
   \([\Phi(h_{13}(b)), \Phi(h_{12}(a))]\), which is `lamE (ofA (kappa c ...))` by
   `TorusExt.commutatorElement_eq`. Here `kappa_tor` computes the pairing of the diagonals
   \((b, 1, b^{-1}, 1, \dots)\) and \((a, a^{-1}, 1, \dots)\) as \(c(a, b)\). Hence
   \(\Phi(d(a, b)) = \) `lamE (ofA (-c(a, b)))`, with coordinate \(-c(a, b)\) in additive
   notation.
5. *The copy of \(K_2\).* Accordingly `MatsumotoKernel.iota` sends \(z\) to
   `lamE (ofA (-z))`; the inversion matches step 4. It is an injective homomorphism
   (`iota_injective`, from `lamP_ofA_injective`), and `hom_d_eq_iota` is the required
   compatibility. This proves injectivity, and the theorem follows.

## Sources

The theorem is H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), §5, Theorem 5.10 and Corollary 5.11,
printed pp. 29–31 (PDF pp. 30–32), for type \(A_{r+2}\). Source ID
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.

The proof follows J. Milnor, *Introduction to Algebraic K-Theory* (1971), §9 (printed
pp. 71–78, PDF pp. 75–82), §12 (printed pp. 109–121, PDF pp. 113–125) and the proof of
Theorem 11.1 (printed p. 121, PDF p. 125). Source ID
`milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`. It differs from Milnor in
the following ways. Matsumoto's set is taken over \(\mathrm{GL}_{r+3}\). The extension group is
the centralizer of the right operations. The homomorphism from the Steinberg group is
constructed directly from lifts of root elements instead of through the universal central
extension of \(\mathrm{SL}(F)\). The signed simple reflection \(N_i\) is Milnor's
\(m_\alpha(-1) = m_\alpha(1)^{-1}\) and is used on both sides (`MatsumotoWeylSet`). Finally,
the torus cocycle sums \(c(u_i, v_j)\) over \(i > j\), where Milnor's product on printed
p. 109 runs over \(i \ge j\). On determinant-one diagonals this inverts the commutator pairing
(`Matsumoto.kappa_eq_neg_sum`): for the diagonals of step 4, Milnor's Lemma 12.1 gives
\(c(b, a)\), while `kappa_tor` gives \(c(a, b) = c(b, a)^{-1}\). This is why the defect maps to
`lamE (ofA (-c(a, b)))` and why `iota` includes the inversion; injectivity of `iota` is all
that the argument needs. The relations for the lifts are proved by the argument of
R. Steinberg, *Lectures on Chevalley Groups* (2016), Chapter 7, proof of Theorem 10, printed
pp. 50–51 (PDF pp. 63–64). Source ID `steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
