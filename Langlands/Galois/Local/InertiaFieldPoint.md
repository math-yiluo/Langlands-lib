# The finite étale action of local inertia

Let \(K\) be a nonarchimedean local field, and let \(\Omega\) be a chosen
separable closure that is algebraically closed. Write \(I\) for the kernel of
the residual Galois action and \(E=\Omega^I\) for its fixed field.
`inertiaFieldPointAction` restricts the continuous action at the geometric
point induced by a \(K\)-point \(j\colon\operatorname{Spec}K\to S\) to \(I\).

`InertiaFieldPointRangeStatement` identifies the image of this action with
the image of the pointed map on finite étale fundamental groups induced by
\(\operatorname{Spec}E\to\operatorname{Spec}K\xrightarrow{j}S\). Both images
act on the same fibre functor of \(S\) based at \(\operatorname{Spec}\Omega\).
The statement takes the finiteness of the fibres of both functors as explicit
hypotheses.

The proof `inertiaFieldPointRange` uses the infinite Galois correspondence.
Inertia is closed in the Krull topology, so restriction of scalars identifies
\(\operatorname{Gal}(\Omega/E)\) with \(I\).
`fundamentalGroupMap_fieldPointGaloisActionAt` then identifies the two actions on
elements of this group. `fieldGaloisSurjectivity` supplies a lift of every
element of the fundamental group over \(E\), giving the reverse containment of
images.
