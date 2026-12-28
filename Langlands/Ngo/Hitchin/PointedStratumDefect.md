# The Picard kernel on the normalization strata of the pointed base

`PointedStratumDefectStatement` combines the product and dimension formulas of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §§4.8.2 and 4.9.1–4.9.5, pp. 68–70, with the constancy in Lemma 5.6.1, p. 100. The local terms use §§3.7.5–3.8.3, pp. 47–49. The result identifies the number used in §§5.6.5–5.6.6, p. 101, before the restriction to the anisotropic open.

Take the line twist over a smooth proper geometrically connected curve, a reduced datum in good characteristic and a represented finite étale splitting torsor. The evaluation is regular and satisfies the root condition. Assume the twisted group is smooth and affine and the scheme of sections is quasi-compact and locally of finite type. Pass to a projective pullback curve over an algebraically closed field. The statement gives the comparison of regular bases and a universal cameral normalization. For each marking it gives existence of normalization strata and a lift to the splitting torsor.

On every radicial stratification of this pointed normalization map there is a single function from stratum indices to natural numbers. At **every scheme point** its value is `deltaAtPoint` of the image on the original regular base. This function is chosen before the lift to the splitting torsor. For each lift the pointed monodromy label is unique. At any geometric point the stratum value is `cameralDelta` of the projected parameter over the geometric field.

The projected toral and splitting coordinates specify a marked split component. Its adapted evaluation and the unit restriction give the fixed comparison map `j` for each indicated basis of the cocharacter lattice. The stack kernel of `j` has a smooth representative isomorphic to the product of the local kernels on the finite discriminant support \(T\). Its `globalDefect`, the sum of their Krull dimensions and the dimension of their product all equal the stratum value \(n\). Each local dimension is the Lie defect for the displayed section arc. Writing \(d_i\) for the order of the full root discriminant and \(c_i\) for the conductor on that arc, the two formulas are

\[
  2n=\sum_{i\in T}(d_i-c_i),\qquad
  2n=\# I\,\deg(D)-\sum_{i\in T} c_i .
\]

The indices are geometric points of the pullback of the original curve to the test field. The comparison concerns the kernel with a trivialization of the extended torsor. Passing to the affine rank of a group of isomorphism classes in §5.6.6 requires additional geometry.
