# Constructing the map on weakly étale neighbourhoods

`proEtaleGeometricSpecialization` proves
`ProEtaleGeometricSpecializationStatement`. The construction realizes
the specialization \(s\leadsto t\) on the spectrum of one strictly
henselian valuation ring. This gives compatible choices for all the
neighbourhoods in the statement.

Write \(K=\overline{\kappa(s)}\). Apply `exists_factor_valuationRing` to
\[
  \mathcal O_{X,t}\longrightarrow\mathcal O_{X,s}
  \longrightarrow\kappa(s)\longrightarrow K.
\]
This gives a valuation subring \(A\subseteq K\) through which the map
factors, with \(\mathcal O_{X,t}\to A\) local. Consequently the induced
map \(a:\operatorname{Spec} A\to X\) sends the closed point to \(t\).
Its composition with \(g:\operatorname{Spec} K\to\operatorname{Spec} A\)
is the chosen geometric point over \(s\) by compatibility of the stalk
maps with specialization.
By `sepClosed_henselian` and `residue_isAlgClosed`, \(A\) is henselian
and its residue field \(k\) is algebraically closed. The restriction of
\(a\) to \(\operatorname{Spec} k\) factors through the chosen geometric
point over \(t\) by extending the residue field map
\(\kappa(t)\to k\) to an embedding of \(\overline{\kappa(t)}\).

Given a lift \(x:\operatorname{Spec}\overline{\kappa(t)}\to U\) to a
weakly étale \(U\to X\), restrict it along the map from
\(\operatorname{Spec} k\) just constructed. The lemma `extend` applies
`Scheme.exists_section_comp_eq_of_weaklyEtale` to
\(U\times_X\operatorname{Spec} A\to\operatorname{Spec} A\).
Projecting the section to \(U\) gives a lift
\(\ell_{U,x}:\operatorname{Spec} A\to U\) of \(a\) with the prescribed
restriction to \(\operatorname{Spec} k\). Two such
lifts agreeing on \(\operatorname{Spec} k\) define a map to
\(U\times_X U\) whose closed point lifts through the diagonal.
Since the diagonal is weakly étale, `extend_unique` extends this lift
and concludes that the two maps to \(U\) coincide.

For any map \(q:U\to V\) over \(X\), both \(q\circ\ell_{U,x}\) and
\(\ell_{V,q\circ x}\) extend the same lift on \(\operatorname{Spec} k\),
so they agree. Thus `local_specialization` sends \(x\) to
\(y=\ell_{U,x}\circ g\) naturally in \(U\). This map from the fibre at
\(t\) to the fibre at \(s\) defines a morphism of site points from
\(s\) to \(t\) by the convention of `GrothendieckTopology.Point.Hom`.
Finally, the image of the point of \(\operatorname{Spec} K\) in
\(\operatorname{Spec} A\) specializes to the closed point. Continuity of
\(\ell_{U,x}\) carries this specialization to the one from the image of
\(y\) to the image of \(x\) in \(U\).
