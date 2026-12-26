# Filtration quotients for even orthogonal groups

`Langlands.Endoscopy.EvenOrthogonal.evenGradedCompact` proves
`EvenGradedCompactStatement`. The proof uses `gradedTransport` and the two
line reduction arguments in `EvenOrthogonalNonsplitIwasawaProof` and
`EvenOrthogonalSplitIwasawaProof`.

First reindex by `Comparison.coordEquiv`. The Gram matrix becomes the
matrix model's `gramUnit`, and the determinant is unchanged. Reindexing on
matrices and on inverse matrices is continuous in both directions. It gives
an open embedding onto the determinant-one matrix model, intertwining its
action with the original one by `Comparison.transport`.

* For nonsquare $d$, use the compact norm lattice model and its reduction
  of isotropic lines. Nondegeneracy follows by testing against inverse Gram
  images of the coordinate vectors. An isotropic vector supported on the
  middle plane satisfies $a^2=db^2$, forcing $b=0$ by nonsquareness and then
  $a=0$. Apply `gradedTransport` directly.
* For square $d$, choose a square root and use the wing basis to put the
  form in split antidiagonal coordinates. Conjugation gives an open embedding
  into the full orthogonal group of this form. Indeed, its image is exactly
  the open set where the determinant differs from $-1$, since an isometry
  has determinant $1$ or $-1$. The form identity follows from
  `wingBasis_twist_form`, and the intertwiner uses the inverse basis matrix.

In the split case the integral subgroup of the full orthogonal group is
compact by closedness in the general linear group and compactness of the
integral matrices with integral inverses. For the first $m$ pairs use
`exists_reduce`. At the last pair a vector surviving the earlier vanishing
conditions has just the two middle coordinates. Isotropy forces their
product to vanish. The identity or the integral isometry swapping the two
coordinates then reduces the line. This swap can have determinant $-1$,
which is why the argument uses the full group here. All axes are now paired,
so the residual space is zero. The split form is nondegenerate by testing
against the reversed coordinate vectors. Apply `gradedTransport` to the
composite embedding. In both cases the topology is transported from the
canonical local field topology using its equality with the specified one.

The namespace `Langlands.Endoscopy.EvenOrthogonal.EvenCompact` keeps the
ingredients of both cases public. `EvenCompact.orth m F` is the full orthogonal
group of the split antidiagonal form `splitGram m`, and `EvenCompact.axes m F`
its isotropic flag coordinates: the standard coordinate vectors paired by
`splitForm F m`, with no anisotropic part. `hyperbolic_reduce`,
`hyperbolic_nondeg` and `hyperbolic_middle` are the line reduction,
nondegeneracy and residual-space facts of the split case, and
`anisotropic_middle` and `anisotropic_nondeg` those of the nonsquare case.
`reindex_mul` and `reindex_form` say that reindexing by
`Comparison.coordEquiv` intertwines matrix multiplication and carries the
Gram pairing of `gram m d` to `gramForm m d`, and `wing_form` says that the
inverse wing basis carries `gramForm m d` to the split form.
