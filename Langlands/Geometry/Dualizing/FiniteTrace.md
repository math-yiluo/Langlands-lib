# Dualizing complexes and finite traces

Let \(K\) be algebraically closed of positive prime characteristic and let
\(\ell\) be a different prime. `FiniteTraceStatement` asks for one family on
all finite type schemes over \(K\), including nonseparated schemes. Here finite
type means locally of finite type and quasi-compact.

The data in `Family` are bounded constructible complexes \(\omega_X\) in
`Perverse.Db` and the following morphisms in the ambient derived categories of
pro-étale modules with condensed \(\overline{\mathbf Q}_\ell\) coefficients.

* Each finite \(f:Y\to X\) has a trace \(t_f:Rf_*\omega_Y\to\omega_X\).
* Each open immersion \(j:U\to X\) has a restriction
  \(r_j:\omega_X\to Rj_*\omega_U\).

The notation \(Rf_*\) denotes `direct` and the composition isomorphism used
below is `directComp`, which transports `rightDerivedLowerStarComp` along the
specified equality of composites. The family must satisfy five conditions.

1. `Normalized` gives simultaneous isomorphisms on separated schemes with
   `dualizingComplex'`, the exceptional inverse image of the unit on the
   point. These identify the finite traces with `separatedTrace`. This last
   map first identifies \(Rf_*\) with \(Rf_!\) by the inverse of the proper
   comparison, then uses the adjoint of
   \(\omega_Y^{\rm sep}\simeq f^!\omega_X^{\rm sep}\) given by the inverse
   of `dualizingComplexComp`.
2. `Transitive` requires \(t_f\circ Rf_*t_g=t_{fg}\) under `directComp` for
   composable finite maps and invertibility of \(t_f\) whenever \(f\) is
   also a universal homeomorphism.
3. `ClosedAdjunction` requires the map
   \[
   \operatorname{Hom}(A,\omega_Z)\longrightarrow
   \operatorname{Hom}(Ri_*A,\omega_X),\qquad
   a\longmapsto t_i\circ Ri_* a
   \]
   to be bijective for every closed immersion \(i:Z\to X\) and every
   bounded constructible \(A\) on \(Z\).
4. `Restricts` says the adjoint \(j^*\omega_X\to\omega_U\) of \(r_j\) is an
   isomorphism.
5. `OpenBaseChange` concerns \(V=Y\times_X U\), with \(p:V\to Y\) open
   and \(s:V\to U\) finite. Then \(r_j\circ t_f\) equals \(Rf_* r_p\)
   followed by the comparison \(R f_*R p_*\simeq R j_*R s_*\) and
   \(Rj_*t_s\).

## Origin and use

This is an internal formulation of the dualizing-complex input to compact
support localization. The separated normalization uses
`WeilConjectures.TraceFormula.Dualizing` and the proper comparison from the
six operations used in `WeilConjectures.TraceFormula.CompactPullback`.
`Langlands.Geometry.Perverse.ImmersionSupport` provides the setting for
support along immersions. The formulation isolates the extension needed to
take ordinary derived sections of \(\omega_X\) on a nonseparated scheme and
dualize the graded groups. In particular transitivity and topological
invariance apply to finite Frobenius maps, while the last three conditions
address localization. The intended application is the compactly supported
trace in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1,
especially 8.1.6 and 8.1.13–14. This family of five conditions is an
auxiliary geometric statement, beyond the counting formulas there.
