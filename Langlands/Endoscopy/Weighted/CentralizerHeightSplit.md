# Splitting the unipotent subgroups of a centralizer along a twisted chamber

This file proves the splitting \(u=u_1u_2\) used in Waldspurger, *À propos du
lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.3, p. 144, to
compare the heights of a point of the connected centralizer \(D\) with its
heights in the twisted group: for a parabolic subgroup \(S\) of \(D\) with Levi
component \(M_R\), contained in the parabolic subgroup \(P_\eta\) of \(G\)
determined by a regular point \(\eta\) of \(\mathfrak a_{\tilde M}\), a point
\(u\) of the unipotent radical \(U_S(F)\) is \(u_1u_2\) with \(u_2\in
U_{P_\eta}(F)\) and \(u_1\in M(F)\) of height \(0\). The source states this in
one line; the file gives the argument through dynamic subgroups.

## Results

- `RootRealization.exists_int_inner`: for a root realization
  `Rr : RootRealization i R` and \(\alpha\in R\), the map
  \(\nu\mapsto\langle\alpha,\) `Rr.vector ν` \(\rangle\) on \(X_*(A_0)\) is an
  additive map to \(\mathbb Z\). A root that pads the space is orthogonal to
  `Rr.space` and gives \(0\); any other root is the vector of a relative root
  \(\chi\) and gives the pairing with \(\chi\).

- `exists_unipotent_split`. The setting: an inclusion `incl : D → G`, Levi
  subgroups `m : M → G` and `r : MR → D` with `rM : MR → M` and
  `r ≫ incl = rM ≫ m`, root realizations `Rr'` of `i' : A₀' → G` (roots `R'`)
  and `Rr` of `i₀ : A₀ → D` (roots `R`) in the same space \(E\), Levi tori
  `V'` of `M` and `V` of `MR`, and a map `g : V'.torus → V.torus` with
  `groupHom g ≫ V.fM ≫ rM = V'.fM` and
  `Rr'.vector (ν ≫ V'.f) = Rr.vector (ν ≫ g ≫ V.f)` for every cocharacter
  \(\nu\). The hypotheses are that the relative roots of \(A_0\) in \(D\) are
  stable under negation (`hneg`) and that for every cocharacter \(\nu\) of
  `V'.torus` with regular vector the dynamic centralizer of
  `groupHom (ν ≫ V'.f) ≫ i'` in \(G\) is represented by `m` (`hreg`).
  Let \(h\) be regular in `Rr'.subtorusSpace V'.f`, `S` a chamber of
  `Rr.subtorusSpace V.f` with `posSet R h ⊆ S`, and `u` in
  `Rr.chamberUnipotent V.f S`. Then `u = u₁ * u₂` where the image of `u₂`
  in \(G(F)\) lies in `Rr'.chamberUnipotent V'.f (posSet R' h)` and the
  image of `u₁` is `rationalPoints.map m x` for a point `x` of \(M(F)\) with
  `localHeight M x = 1`.

## Proof of `exists_unipotent_split`

1. `S` is the chamber of a cocharacter \(\mu\) of `V.torus`
   (`RootRealization.exists_chamberUnipotent_eq`), and `u` lies in the
   dynamic unipotent subgroup \(U_D(\mu)\).
2. The roots of \(R\) vanishing at \(h\) have integral inner products with the
   vectors of `V'.torus` (`RootRealization.exists_int_inner` through `g`).
   By `exists_sign_of_inner_eq_zero` there is a cocharacter \(\nu\) of
   `V'.torus` whose vector \(y\) is orthogonal to these roots and has the
   signs of \(h\) on \(R\cup R'\). By `isRegular_and_posSet_eq_of_sign`,
   \(y\) is regular with `posSet R' y = posSet R' h`, so the chamber subgroup
   of `posSet R' h` is \(U_G(\nu)(F)\) (`RootRealization.chamberUnipotent_eq`).
   Every root of \(R\) positive at \(y\) is positive at \(h\).
3. \(P_D(\mu)\le P_D(\nu)\), by
   `RelativeRoot.parabolic_le_iff_nonnegative_rootSupport` (with
   `dynamicConnected`): let \(\chi\) be a relative root with
   \(\langle\chi,\mu\rangle\ge0\) and \(\alpha\in R\) its vector
   (`RootRealization.exists_root_vector_of_mem_relativeRoots`). If
   \(\langle\alpha,x\rangle=0\) at the regular vector \(x\) of \(\mu\), then
   \(\alpha\) is orthogonal to `Rr.subtorusSpace V.f`, which contains \(y\).
   If \(\langle\alpha,x\rangle>0\) and \(\langle\alpha,y\rangle<0\), the
   vector \(\alpha'\) of \(-\chi\) is positive at \(y\), hence at \(h\), hence
   lies in `posSet R h ⊆ S = posSet R x`, against
   \(\langle\alpha',x\rangle=-\langle\alpha,x\rangle<0\).
4. So `u` lies in \(U_D(\mu)\cap P_D(\nu)\), which is the product
   \((U_D(\mu)\cap Z_D(\nu))\cdot(U_D(\mu)\cap U_D(\nu))\)
   (`Dynamic.unipotent_inf_parabolic_eq_mul`); this gives `u₁` and `u₂`.
5. The composite of \(\nu\) with `incl` is `groupHom (ν ≫ V'.f) ≫ i'`, by the
   compatibilities of the Levi tori. By functoriality of dynamic subgroups
   (`Dynamic.unipotent_le_comap`, `Dynamic.centralizer_le_comap`), `u₂` maps
   into \(U_G(\nu)(F)\) and `u₁` into \(Z_G(\nu)(F)\), which is the image of
   \(M(F)\) by `hreg` (`SubgroupFunctor.rationalPoints_eq_range`); this gives
   `x`.
6. The map `m` is a closed subgroup
   (`Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer`), so
   \(U_M(\mu_M)\) is the preimage of \(U_G(\mu_M\circ m)\)
   (`Dynamic.unipotent_eq_comap_of_isClosedSubgroup`), where
   \(\mu_M\) = `groupHom μ ≫ V.fM ≫ rM`; as \(\mu_M\circ m\) is the composite
   of \(\mu\) with `incl`, `x` lies in \(U_M(\mu_M)(F)\). Every rational
   character of \(M\) is \(1\) on it
   (`Plancherel.rationalCharacterEval_eq_one_of_mem_unipotent`), so `x` lies
   in `Plancherel.rationalCommonNormKernel M`, the kernel of
   `Plancherel.rationalNormLogarithm M`, and `localHeight M x = 1`.
