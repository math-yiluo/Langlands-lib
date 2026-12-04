# Lie lattice reflection through tame cyclic extensions

## Statement

`MaximalUnramified.TameLieLatticeReflectionStatement` concerns a
nonarchimedean local field \(F\) with maximal unramified extension \(K\)
and integers \(\mathcal O_K\). Let \(E/K\) be a finite cyclic Galois
extension whose degree \(|\mathrm{Gal}(E/K)|\) is not divisible by the
residue characteristic. Let \(S\) be a domain with fraction field \(E\)
that is finite and projective as an \(\mathcal O_K\)-module. Let \(G\) be an
affine group of finite type over \(K\). Take a smooth model \(M\) of \(G\)
over \(\mathcal O_K\) and a smooth model \(N\) of \(G_E\) over \(S\). Assume:

- the subgroup \(N(S)\subseteq G(E)\) is stable under coefficient
  conjugation by every \(\sigma\in\mathrm{Gal}(E/K)\);
- the preimage of \(N(S)\) under \(G(K)\to G(E)\) is \(M(\mathcal O_K)\).

Then a generic tangent vector \(X\in\operatorname{Lie}(G)\) lies in the Lie
lattice of \(M\) exactly when its coefficient extension
\(X\otimes 1\in\operatorname{Lie}(G_E)\) lies in the Lie lattice of \(N\).
The theorem `MaximalUnramified.tameLieLatticeReflection` proves the
statement at every universe level. The same assertion with explicit
arguments is `MaximalUnramified.mem_lieLattice_iff_of_tame_pointReflection`.

## Proof

Write \(H=R_{E/K}(G_E)\) for the affine Weil restriction, with the Galois
action of \(\Theta=\mathrm{Gal}(E/K)\) through coefficient conjugation and
the Weil unit \(c\colon G\to H\).

1. *The Weil unit represents the fixed points.* `isAffineHom_weilGroup`
   shows that \(H\) is affine over \(K\).
   `isFixedPointRepresentation_unit` shows that \(c\) represents the
   \(\Theta\)-fixed points of \(H\). The unit is a closed immersion, hence a
   monomorphism. Its points are fixed, and every fixed point lifts, by the
   Galois fixed-point description of Weil restriction over fields.
2. *The restricted model.* `weilModel` is the model
   `IntegralModel.AffineWeilGeneric.model` of \(H\) over \(\mathcal O_K\)
   obtained by restricting \(N\) along \(S/\mathcal O_K\). It is smooth
   (`weilModel_isSmooth`). Its integral points are the points of
   \(H(K)=G(E)\) lying in \(N(S)\) (`weilModel_integralPoints`).
3. *Descent data.* Coefficient conjugation on \(G(E)\) corresponds to the
   Galois action on \(H(K)\). So the stability hypothesis makes the
   integral points of `weilModel` \(\Theta\)-stable (`weilModel_stable`,
   from `map_unitGaloisAut_comap_rationalPointsEquiv`). The unit composed
   with \(H(K)\cong G(E)\) is the coefficient extension
   \(G(K)\to G(E)\). So the point hypothesis says that these integral
   points pull back along \(c\) to \(M(\mathcal O_K)\)
   (`weilModel_comap_unit`, from `comap_unit_comap_rationalPointsEquiv`).
4. *Fixed-point model.* With these data and the tameness of \(\Theta\),
   the Library theorem `MaximalUnramified.stableSubgroupFixedModel` gives
   `HasFixedPointModel` for \(c\), \(M(\mathcal O_K)\) and the integral
   points of `weilModel`. The smooth ambient model is `weilModel` itself.
5. *Lie lattices.* `MaximalUnramified.fixedPointLieLattice` then shows
   that the preimage of the Lie lattice of `weilModel` under the
   differential of \(c\) is the Lie lattice of \(M\).
6. *Back to \(N\).* `mem_weilModel_lieLattice_unit_iff` rests on the module
   `AffineWeilLieLattice`. It shows that the differential of \(c\) lands in
   the Lie lattice of `weilModel` exactly when \(X\otimes 1\) lies in the
   Lie lattice of \(N\). There the dual-number kernel of the Weil
   restriction is identified with the dual-number kernel of \(G_E\), and
   the differential of the unit becomes coefficient extension. Combining
   this with step 5 gives the statement.

## Source

The descent in steps 3–5 is the model clause
\(\mathcal G_{x,f}=(\mathcal H_{x,F})^{\Theta}\) of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition 12.9.4, printed
pp. 464–465 (PDF pp. 495–496). That clause uses \(H=R_{L/K}(G_L)\) and
\(\Theta=\mathrm{Gal}(L/K)\) for a finite tamely ramified Galois extension
\(L/K\). Its proof applies Proposition 12.8.5 (printed pp. 462–463), which
is the general fixed-point model comparison stated in
`MaximalUnramified.StableSubgroupFixedModelStatement`. Here the comparison
is made for arbitrary smooth models \(M\), \(N\) related by exact point
reflection and Galois stability, not only for the Moy–Prasad models. The
conclusion concerns Lie lattices in the sense of §13.3.1 rather than the
groups. The registered source is
`kaletha-prasad-2023-bruhat-tits-new-approach` with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
