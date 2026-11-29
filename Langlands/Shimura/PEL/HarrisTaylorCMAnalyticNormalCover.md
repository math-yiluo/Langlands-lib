# Normal Galois covers of the analytic CM tower

Let \(V\) be a normal open subgroup of \(U\) among the small CM levels.
The construction uses the chosen representations of the CM moduli functors
and geometric coarse rigidity at \(U\), the hypothesis that an admissible
coarse-level object over an algebraically closed field has trivial
automorphisms in the level equivalence. Let \(K\) be a complete nontrivially
normed nonarchimedean field with an algebra structure over the CM base
field. The fields, schemes and analytic atlas indices here lie in
universe zero.

`cmFieldSeparatedNormalQuotientAction` applies the field pullback functor
to the represented quotient action and views its maps in the full
subcategory of separated schemes locally of finite type over \(K\).
For a representative of \(U/V\) the endomorphism is the image of the
inverse right transporter. This convention gives a left action and fixes
the forgetting map to the coarse level.

`cmFieldAnalyticNormalGaloisCover` equips the actual analytic forgetting
map \(X_{V,K}^{\mathrm{an}} \to X_{U,K}^{\mathrm{an}}\) with the analytic
Galois cover structure for \(U/V\). Surjectivity and étaleness come from
the corresponding represented scheme results and their base-change
properties. The normal kernel comparison on the represented schemes
provides the unique transporter for any two field-valued points with
equal image over the coarse level. For the base-changed points,
naturality identifies the first projections and equality over the coarse
level gives equality of their maps to \(\operatorname{Spec} K\).
Extensionality for the field pullback then identifies the points.
`analytificationGaloisCover` transfers the resulting graph decomposition
to the analytic self-pullback. The equality
`cmFieldAnalyticNormalGaloisCover_deck` compares the induced action with
the analytic normal quotient action by evaluating both on representatives.

The algebraic normal-level construction is in Harris and Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties* (2001),
III.1, printed p. 91 (PDF p. 99), in the paragraph on representability,
right transport and the Galois cover at normal level. The analytic
construction uses the Berkovich definition of a Galois étale covering
in *Étale cohomology for non-Archimedean analytic spaces* (1993), §4.1,
p. 85, following Proposition 4.1.8.

- Literature ID `harris-taylor-2001-geometry-cohomology-simple-shimura`,
  SHA-256 `5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`.
- Literature ID `berkovich-1993-etale-cohomology`,
  SHA-256 `06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.
