# Proof of the reduction for the connected centralizer

`Langlands.Endoscopy.Weighted.centralizerModelReduction` proves
`CentralizerModelReductionStatement` (see
[CentralizerModelReduction](CentralizerModelReduction.md)): from
`IntegralFixedStatement`, `FixedLeviCentralizerStatement` and
`Langlands.Geometry.Building.ReductiveModelTorusStatement` it derives
`CentralizerModelStatement`, Waldspurger's assertion that the connected
centralizer \(D=G_\eta\) of a prime-to-\(p\) point \(\eta\) of the twisted
Levi coset is in good position (*À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), §4.3, p. 142). The proof follows the five
steps listed in the statement's page; this page describes how the Lean proof
carries them out.

Throughout, `T : TwistedLeviModel B U m` and `P : CentralizerPoint T i j`,
\(b:\operatorname{Spec}F\to\operatorname{Spec}\mathcal O_F\) is the generic
point, and \(\alpha=\)`Aut.of P.adjoint` is \(\mathrm{Ad}(\eta)\) on \(G\).

## Auxiliary lemmas

The namespace `Langlands.Endoscopy.Weighted.CentralizerModelReduction`
contains five lemmas.

- `aut_pow_comm`: if \(e\circ b=a\circ e\) (in diagrammatic order
  `e ≫ b = a ≫ e`) for automorphisms \(a,b\), the same holds for
  \(a^k,b^k\). By induction on \(k\).
- `map_pow_apply`: on rational points, the power \(\alpha^n\) acts as the
  \(n\)-th power of the permutation induced by \(\alpha\). By induction on
  \(n\).
- `adjoint_pow_eq_one`: if \(j(\eta)^n=1\) in the realization, then
  \(\alpha^n=1\). The realization gives
  \(i(\mathrm{Ad}(\eta)g)=j(\eta)\,i(g)\,j(\eta)^{-1}\) (from
  `TwistedRealization.right` and `TwistedSpace.right_eq_left_ad`), so
  \(i(\alpha^n g)=j(\eta)^n i(g) j(\eta)^{-n}=i(g)\), and \(\alpha^n g=g\)
  for every \(g\in G(F)\) because the embedding \(i\) is injective. The group
  \(G\) is smooth, hence geometrically reduced, and its rational points are
  dense (`hasDenseRationalPoints_of_localField`), so
  `hom_ext_of_denseRationalPoints` gives \(\alpha^n=\mathrm{id}\).
- `exists_hom_of_isClosedImmersion`: let \(c:\mathcal C\to\mathcal N\) be a
  morphism of \(\mathcal O_F\)-models extending \(j:H\to G\) whose underlying
  morphism is a closed immersion, and let \(\varphi:\mathcal M\to\mathcal N\)
  extend \(t\circ j\) for some \(t:T\to H\). Then there is a morphism of
  models \(\mathcal M\to\mathcal C\) extending \(t\). The generic fibre of
  \(\mathcal M\) is scheme-theoretically dense in \(\mathcal M\), and the
  composite through it factors through \(\mathcal C\), so
  `exists_over_factor_of_schematic_precomp` factors \(\varphi\) through
  \(c\). The factor is a group homomorphism since \(c\) is a monomorphism
  (`IntegralModel.SchematicClosureConstruction.isMonHom_of_comp_mono`), and
  its generic fibre is \(t\) after cancelling the monomorphism
  \(c_F\). This is a variant of
  `IntegralModel.Hom.exists_comp_eq_of_isClosedImmersion` with the target
  map prescribed on the generic fibre.
- `waldspurgerGroupBound_of_isClosedSubgroup`: `WaldspurgerGroupBound F G`
  implies `WaldspurgerGroupBound F M` for a closed subgroup \(e:M\to G\).
  A closed subgroup of \(M_{\bar F}\) is a closed subgroup of \(G_{\bar F}\)
  through \(e\), so the bound for \(G\) applies; the dimension condition
  uses that the Lie algebra map of the monomorphism \(e\) is injective
  (`lieKernelHom_injective`), so \(\dim\operatorname{Lie}M\le
  \dim\operatorname{Lie}G\).

## The proof

1. **Integral automorphisms.** By `P.integral`, \(x\) is the image of an
   integral section \(s_x\) of the model of the Levi subgroup. Its images
   \(s=\)`rationalPoints.map T.inclusion.hom sx` in the ambient model and
   \(s_P\) in the parabolic model define
   \(\theta=\)`T.act ≪≫ innerIso s`, \(\theta_P=\)`T.actP ≪≫ innerIso sP`,
   \(\theta_M=\)`T.actM ≪≫ innerIso sx`. They are intertwined by `T.p` and
   `T.l` (fields `preservesP`, `preservesM` and `innerIso_hom_comp`). The
   generic fibre of \(\theta\) is \(\alpha\): `T.act` extends `T.δ`, the
   inner automorphism by \(s\) extends \(\mathrm{Int}(x)\)
   (`baseChange_innerIso_hom`), and
   `T.ambient.integralPointMap s = rationalPoints.map m P.x` by
   `integralPointMap_naturality`.
2. **Generic fibres.** Base change along \(b\) gives the generic fibre
   \(M_g\) of the Levi model, \(P_g\) of the parabolic model, closed
   subgroups \(l_g:M_g\to P_g\), \(p_g:P_g\to G\) (the latter composed with
   the generic isomorphism of the ambient model), and automorphisms
   \(\alpha_P\), \(\alpha_M\) with \(p_g\alpha=\alpha_P p_g\) and
   \(l_g\alpha_P=\alpha_M l_g\). The composite \(\iota=l_g p_g\) is a closed
   immersion and equals the generic isomorphism followed by \(m\).
3. **Finite order.** `P.finite` gives \(n>0\) prime to the residue
   characteristic with \(j(\eta)^n=1\), so \(\alpha^n=1\) by
   `adjoint_pow_eq_one`. By `aut_pow_comm`,
   \(\iota\alpha^n=\alpha_M^n\iota\), so \(\alpha_M^n=1\) after cancelling
   the monomorphism \(\iota\).
4. **The model of \(D\).** `IntegralFixedStatement`, applied to the ambient
   model, \(\alpha\), \(\theta\) and `P.incl` (a neutral representative of
   the fixed group by `P.represents`), gives a reductive model
   \(\mathcal N_D\) of \(D=\)`P.D`, a closed morphism of models
   \(e_D:\mathcal N_D\to\) ambient model, and
   \(\mathcal N_D(\mathcal O_F)=K\cap D(F)\) by `T.level`.
5. **The model of \(D_M\).** The levi model, viewed as a model of \(M_g\),
   carries \(\theta_M\) extending \(\alpha_M\). The bound for \(M_g\) comes
   from `waldspurgerGroupBound_of_isClosedSubgroup` applied to \(\iota\).
   `exists_smooth_fixed` gives a smooth fixed subgroup \(H_M\) of
   \(\alpha_M\); \(D_M\) is its identity component, a neutral representative
   of the fixed group. `IntegralFixedStatement` gives a reductive model
   \(\mathcal N_M\) of \(D_M\) and a morphism of models into the Levi model.
6. **The torus.** `ReductiveModelTorusStatement` applied to
   \(\mathcal N_M\) gives a maximally split maximal torus \(t_M:T^*\to D_M\)
   and a torus model \(\mathcal T\) over \(\mathcal O_F\) with a morphism of
   models \(\mathcal T\to\mathcal N_M\) extending \(t_M\).
7. **\(D_M\) inside \(D\).** The map \(D_M\to M_g\to G\) is
   \(\alpha\)-fixed, so it factors through the fixed group of \(\alpha\)
   (`SubgroupFunctor.IsRepresentedBy.factorHom P.represents`) and, \(D_M\)
   being connected, through \(D\) (`IdentityComponent.factor`); call this
   \(f:D_M\to D\).
8. **Maximally split in \(D\).** The parabolic \(p_g\) and Levi \(l_g\) are
   relative parabolic and Levi subgroups (base change of `T.parabolic` and
   `T.isLevi`), stable under \(\alpha\). `FixedLeviCentralizerStatement`
   gives a split torus \(A\to D\) whose centralizer is \(f\). Both \(D\)
   and \(D_M\) are connected reductive, being generic fibres of reductive
   models, and `isMaximallySplitMaximalTorus_comp_centralizer` shows that
   \(t_M f:T^*\to D\) is a maximally split maximal torus of \(D\).
9. **The torus in the model of \(D\).** The composite of the torus model,
   \(\mathcal N_M\to\) Levi model and `T.l ≫ T.p` is a morphism of models
   extending \(t_M f\) followed by `P.incl`. Since \(e_D\) is a closed
   immersion, `exists_hom_of_isClosedImmersion` factors it through
   \(\mathcal N_D\), with generic fibre \(t_M f\).

The witness of `CentralizerModelStatement` is the torus \(T^*\) with
\(t=t_M f\), the map \(T^*\to M\) through \(D_M\), the model
\(\mathcal N_D\) and the torus model \(\mathcal T\).
