# Decay of the coefficients of Harish-Chandra's map along a twisted torus

The module proves part (ii) of the lemma of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, IX.1.5 (printed
p. 989), from Harish-Chandra's lemma:

`harishChandraCoefficientsLimit_of_harishChandraMap :
HarishChandraMapStatement → HarishChandraCoefficientsLimitStatement`.

## The statement

Let \(\mathfrak g\) be a finite-dimensional complex Lie algebra, let
\(\mathfrak h\) be a split Cartan subalgebra, let \(\mathfrak q\)
(`rootSubmodule H`) be the sum of the root spaces, and let
\(\sigma\) be an automorphism of \(\mathfrak g\) normalizing
\(\mathfrak h\). Let \(X_0 \in \mathfrak h\) be real-regular, and let
\(X_j \in \mathfrak h\) be fixed by \(\sigma\) with
\(\operatorname{Re}\chi(X_j) \to \infty\) for every root \(\chi\) with
\(\operatorname{Re}\chi(X_0) > 0\). Let \(\tau_j\) act on each
\(\mathfrak g_\chi\) by \(e^{\chi(X_j)}\), and assume that every
\(\sigma_j = \tau_j \circ \sigma\) is a regular twist. Let
\(V \in U(\mathfrak g)\) commute with the \(\sigma\)-fixed vectors of
\(\mathfrak h\). Let \(Y\) be a basis of the symmetric tensors
\(\operatorname{Sym}(\mathfrak q)\) with \(Y_{k_0} = 1\) and the other
vectors of constant term zero (`IsUnitNormalized`), and \(B\) a basis of
\(S(\mathfrak h)\). If \(a_j\) are the coefficients of \(V\) in the
expansion through \(\Gamma_{\sigma_j}\) (`IsHarishChandraExpansion`),
then \(a_j(k, l) \to 0\) for every \(k \ne k_0\) and every \(l\).

The proof uses only \(Y_{k_0} = 1\), not the condition on the other
basis vectors.

## The proof

Harish-Chandra's lemma (`HarishChandraMapStatement`), applied to the
regular twist \(\sigma_j\), gives \(\sigma_j(\mathfrak q) \subseteq
\mathfrak q\) and the injectivity of
\(\Gamma_{\sigma_j}\) (`symmetricHarishChandraMap`).

1. **A polynomial preimage.** `exists_polyFamily_preimage` gives a
   polynomial family \(u\) on \(\operatorname{End}(\mathfrak q)\) with
   \(\Gamma_C(u(C)) = V\) for every \(C\) (`hcFamilyMap`). Its transport
   \(W(C) = (\operatorname{Tens}(C) \otimes 1)(u(C))\)
   (`transportFamily`) is again a polynomial family.
2. **The inverses \(C_j\).** The map \(A_j = (\sigma_j - 1)|_{\mathfrak q}\)
   is injective (`eq_of_twist_sub_eq`), hence bijective since
   \(\mathfrak q\) is finite-dimensional; let \(C_j = A_j^{-1}\). Then
   \(\Gamma_{\sigma_j}(W(C_j)) = \Gamma_{C_j}(u(C_j)) = V\)
   (`symmetricHarishChandraMap_transportFamily`). Since
   \(\Gamma_{\sigma_j}\) is injective, \(a_j\) is the coordinate vector
   of \(W(C_j)\) in the basis \(Y \otimes B\)
   (`eq_repr_of_isHarishChandraExpansion`).
3. **Convergence.** `exists_weakLimit_twistInverse` gives
   \(C_\infty \in \operatorname{End}(\mathfrak q)\) with \(C_j \to
   C_\infty\) weakly and \(\rho_{j'} \circ C_\infty \to 0\) weakly, where
   \(\rho_{j'}\) is the restriction of \(\tau_{j'}\) to \(\mathfrak q\)
   (`weightExponential_mem_rootSubmodule`). Since \(W\) is a polynomial
   family, \(W(C_j) \to W(C_\infty)\) weakly
   (`WeakTendsto.polyFamilies`).
4. **Invariance.** For all \(j, j'\), the vector \(W(C_j)\) is fixed by
   \(\operatorname{Tens}(\rho_{j'}) \otimes 1\)
   (`map_symTensMap_transportFamily`). The hypotheses of that lemma hold:
   \(\tau_{j'}\) fixes \(\mathfrak h\) pointwise
   (`weightExponential_apply_of_mem`), commutes with \(\sigma\)
   (`weightExponential_comm`, because \(X_{j'}\) is fixed by \(\sigma\))
   and with \(\tau_j\) (`weightExponential_comm_weightExponential`), and
   its extension to \(U(\mathfrak g)\) fixes \(V\)
   (`envelopingMap_eq_self_of_commute`, because \(V\) commutes with
   \(X_{j'}\)). Letting \(j \to \infty\), and using that linear maps
   preserve weak limits and that weak limits are unique, \(W(C_\infty)\)
   is fixed by \(\operatorname{Tens}(\rho_{j'}) \otimes 1\) for every
   \(j'\).
5. **The torus goes to infinity.** Since \(\operatorname{Tens}\) is
   multiplicative (`map_symTensMap_comp`),
   \[
     W(C_\infty) = (\operatorname{Tens}(\rho_{j'}) \otimes 1)\, W(C_\infty)
     = (\operatorname{Tens}(\rho_{j'} \circ C_\infty) \otimes 1)\,
       u(C_\infty)
   \]
   for every \(j'\). The right side is a polynomial family
   (`map_symTensMap_mem_polyFamilies`) evaluated at
   \(\rho_{j'} \circ C_\infty \to 0\), so it tends weakly to
   \((\operatorname{Tens}(0) \otimes 1)\, u(C_\infty)\). The left side
   does not depend on \(j'\), so
   \(W(C_\infty) = (\operatorname{Tens}(0) \otimes 1)\, u(C_\infty)\).
6. **The coefficient vanishes.** \(\operatorname{Tens}(0)\) maps a
   tensor to its constant term times \(1 = Y_{k_0}\) (`tensMap_zero`), so
   \((\operatorname{Tens}(0) \otimes 1)\, s\) has coordinate \(0\) on
   \(Y_k \otimes B_l\) for \(k \ne k_0\)
   (`repr_map_symTensMap_zero`). Hence the \((k, l)\) coordinate of
   \(W(C_\infty)\) is \(0\). Coordinates are linear forms, so
   \(a_j(k, l)\), the \((k, l)\) coordinate of \(W(C_j)\), tends to
   \(0\).

## Auxiliary results

- `tensMap_comp`, `symTensMap_comp`, `map_symTensMap_comp`:
  \(\operatorname{Tens}(D \circ C) = \operatorname{Tens}(D) \circ
  \operatorname{Tens}(C)\), on the tensor algebra, on the symmetric
  tensors, and after tensoring with the identity.
- `tensMap_zero`: \(\operatorname{Tens}(0)\) is the composite of the
  constant-term map `TensorAlgebra.algebraMapInv` with the unit.
- `eq_of_forall_weightSpace`: two linear endomorphisms of
  \(\mathfrak g\) that agree on every weight space agree, since the
  weight spaces span \(\mathfrak g\).
- `weightExponential_apply_of_mem`, `weightExponential_mem_rootSubmodule`,
  `weightExponential_comm`, `weightExponential_comm_weightExponential`:
  an automorphism \(\tau\) acting on each \(\mathfrak g_\chi\) by
  \(e^{\chi(Z)}\) fixes \(\mathfrak h = \mathfrak g_0\) pointwise and
  preserves \(\mathfrak q\). If \(\sigma Z = Z\), then \(\tau\) commutes
  with \(\sigma\): \(\sigma\) maps \(\mathfrak g_\chi\) to
  \(\mathfrak g_{\chi \circ \sigma^{-1}}\), and
  \((\chi \circ \sigma^{-1})(Z) = \chi(Z)\). Two such automorphisms
  commute, since both act on each weight space by scalars.
