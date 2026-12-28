# Central translates on a fixed local height slice

In the proof of Lemma 5.1 of Arthur, *A stable trace formula III*, §5, a fixed parabolic component and height are used to reduce the central translates of unipotent orbital integrals to a finite family, first in the ordinary comparison (pp. 63–64), then in the endoscopic comparison (pp. 69–70). The spectral expressions use unramified twists and height equivariance (pp. 65–68 and 70). This module gives a sufficient criterion for the finite reduction using the Fourier densities and the central action on that component. It does not require a choice of linearly independent orbital forms.

## Hypotheses

Use a group $C$ of central translations and a subgroup $Z$ of periods. A height chart $D$ on $C$ has linear part $d$ and a possibly nonzero origin. The height of $z$ is taken modulo the subgroup $d(Z)$. The test space $A$ is a subspace of $E$ and $\varphi$ is a linear spectral transform on $A$. Write $J_{z,r}$ for the form `orb z r` on $E$, with $r$ a unipotent label. `CentralOrbitSlice` at height class $q$ requires the following data.

* The kernel of $d$ is compact. On $A$ all rows at a height class different from $q$ vanish. Translation of the row index by a fixed $u\in Z$ multiplies all the rows on $A$ by the same scalar.
* For each $k\in\ker d$ and $f\in A$ there is a $g\in A$ with $J_{kz,r}(f)=J_{z,r}(g)$ for all $z,r$. At each tempered point $e(t)$ the transform of $g$ is that of $f$ multiplied by $\omega(k)\tau_t(\ell(k))$, where $\ell$ is the linear part of a second height chart $L$ and $\tau_t(0)=1$. This permits an unramified twist on a Levi with its own height restricted to the centre.
* Every row on $A$ is given by a `FourierDensity` against $\varphi(f)(e(t))$ for the specified measure.

## Reduction

Assume the target of $\ell$ is torsion-free. `zero_on_compact_height_kernel` uses local constancy of the second height and compactness to show that $L$ has finite image on $\ker d$. For $k$ in that kernel, the heights of its nonnegative powers would all be distinct if $\ell(k)$ were nonzero. In `compact_translate`, the multiplier of the transform therefore becomes the constant $\omega(k)$. Taking it out of the integral gives $J_{kz,r}(f)=\omega(k)J_{z,r}(f)$.

If the height class contains a central element $z_0$, any other $z$ in the class is $ku z_0$ for some $u\in Z$ and $k\in\ker d$, by `isHeightProjection_mk`. Hence all the rows at $z$ are the same scalar multiple of their counterparts at $z_0$. A row outside the class is zero. When the class has no such element, all rows vanish and the identity element serves as $z_0$. This proves `exists_representative` and `kernel_eq`, the latter identifying membership of $f\in A$ in `localDoubleZero orb` with vanishing of the rows at $z_0$.

With finitely many unipotent labels, `orbitalSpectrum` enumerates just these rows by a finite ordinal. Using their densities together with the Haar measure, affine character and invariant multiplier hypotheses of `OrbitalSpectrum` gives the orbital input to `OrbitalSpectrum.localSpectrum`. The concrete translation laws, compact kernel, Fourier densities and spectral transform properties require verification on the component in question. The discrete expansion is a separate input to the local comparison.
