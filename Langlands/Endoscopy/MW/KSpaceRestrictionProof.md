# Descent and enumeration on the selected components

`kSpaceExistenceReduction` proves the [restriction and reduction statements](KSpaceRestriction.md), implementing the choice of rational origins from Mœglin and Waldspurger, vol. 1, I.1.11, p. 17. We use the [fixed-image criterion](KSpaceProof.md) for the [rational coordinate model](KSpace.md).

Write $b$ for the base index, $\phi_i=\phi_{bi}$ and $c_i(\sigma)=\pi_b f.u_{bi}(\sigma)$. The frame composition laws imply that the diagonal group maps are identities and the diagonal cochains are trivial. In particular $b$ is selected. For each selected $i$ choose $t_i$ with
\[
 t_i\theta(c_i(\sigma))=c_i(\sigma)\sigma(t_i).
\]
Over the algebraic closure pull $\operatorname{Int}(t_i)\theta$ back by $\phi_i$. On every test scheme the inner descent equation of the frame and the displayed identity show that this automorphism is Galois invariant. In `descendReal` we identify the algebraic closure with the complex numbers to establish finite dimensionality, apply `LocalGroupIso.isIndependent_of_galois` and descend the automorphism along the faithfully flat quasi-compact field extension. This gives a real group scheme automorphism $\theta_i$. At $b$ use the chart $(1,\theta)$ itself.

The shift from $j$ to $i$ is $\phi_i^{-1}(t_j t_i^{-1})$. Applying $\phi_i$ reduces intertwining to the formula for $\theta_i$ and composition to cancellation of $t_j^{-1}t_j$. For descent we prove a comparison with an arbitrary ordinary index $j$. Put $v=\phi_i(\pi_i f.u_{ij}(\sigma))$ and $c=c_i(\sigma)$. Then $c_j(\sigma)=vc$. For a geometric point $g$ of $G_i$, write $y=\phi_i(g)$. Applying $\phi_i$ to the descent equation for $g$ gives
\[
 y(t_i\theta(v)t_i^{-1})=v(c\,\sigma(y)c^{-1}).
\]
Multiplying on the right by $c\,\sigma(t_i)=t_i\theta(c)$ gives precisely the descent equation for $yt_i$ at $b$ with cochain $f.u_{bj}$. This is reversible. For the shift, $yt_i=t_j$, so descent follows.

Given a cocycle with fixed projected class at $i$, the ordinary K-condition supplies a unique $j$ with that projected class. Inverting the cohomology witness and applying `fixedImage_of_same` gives a solution $g$ of the descent equation for $f.u_{ij}$. The comparison gives a solution for $f.u_{bj}$, so $j$ is selected. Uniqueness on the subtype follows from ordinary uniqueness. This proves `kSpaceRestriction`. Finally, assuming ordinary existence, identify the specified group with the supplied component, choose a frame from its class and use the restriction with this base. The distinguished chart gives the required equality of twists.
