# Exchanging the two root coordinates

This is a rank-one calculation for the exceptional pair in Halleck-Dubé,
Lemma 16.21, pp. 159–160. Let $L$ be the inertia fixed field, and let
$K_L$ denote the integral points of the Levi model over $L$. Fix a lifted
root and its binary map. With $u_+$ the upper root coordinate, the lower
coordinate $u_-$ descends to $L$ by inertia equivariance. Write

$$
n=u_-(-1)u_+(1)u_-(-1),\qquad
d(s)=u_-(-s^{-1})u_+(s)u_-(-s^{-1})n^{-1}\quad(s\in L^\times).
$$

Their geometric images are the images under the binary map of the Weyl
matrix with first row $(0,1)$ and second row $(-1,0)$ and of the
diagonal matrix with entries $s,s^{-1}$, respectively.

For an integral Levi, $n\in K_L$ by integrality of the simple Weyl
representative and its transporting element. Since
$u_-(s)=nu_+(-s)n^{-1}$, the lower coordinate belongs to $K_L$ exactly
when $s$ is integral. Multiplication of the corresponding two by two
matrices gives `opposite_factor`,

$$
u_-(s)u_+(-s^{-1})n=d(s^{-1})u_+(s).
$$

In particular, if $s^{-1}$ is integral then
$u_-(s)K_L=d(s^{-1})u_+(s)K_L$. The proof of `opposite_coset` uses
integrality of the two right factors on the left side of the identity.
