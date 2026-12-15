# Invariant measure in triangular coordinates

`ellipticFrames` consists of pairs $(u,t)$ with $u\ne0$. They describe matrices with rows $(u,t)$ and $(0,1/|u|)$. Right multiplication by the matrix of $(v,s)$ sends $(u,t)$ to $(uv,us+t/|v|)$. The file uses the opposite product `frameProduct` so this action is by left translations.

The extended linear map `frameRight` preserves plane volume. Factor it as a shear followed by independent scalings with reciprocal absolute values. Since the omitted line is null, the restriction of volume to the open set of frames is a Haar measure for the opposite product.

`integral_frame_height` treats any continuous bijection $j$ from these frames to a second countable Hausdorff space with Borel measure finite on compacts. Assume frame translations correspond under $j$ to measure-preserving transformations. The pulled back measure is left invariant and finite on compacts, hence proportional to the frame Haar measure. The measurable embedding property follows from the Polish space structure of the open set of frames.

Consequently a single real constant $c$ works for all $b>0$, continuous complex functions $f$ and measurable profiles $\varphi$ satisfying $f(j(z))=\varphi(bH(z))$ wherever the elliptic height $H$ exceeds one. Namely,
$$b\int f\,d\nu=c\int_b^\infty \varphi(w)\,dw.$$
This is `integral_ellipticHeight` with the Haar proportionality factor absorbed in $c$.
