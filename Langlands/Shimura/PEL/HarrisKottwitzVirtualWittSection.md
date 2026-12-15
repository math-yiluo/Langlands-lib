# The section order of a returned Frobenius frame

`WittQuadratic.sectionOrder` takes the additive Witt order of the section norm at the selected embedding. Suppose the periodic embedding agrees with the chart embedding in the comparison closure, the twisted entry $\delta$ has the given virtual cocharacter, and $[E:\mathbf Q]n$ is even. Write $H$ for the sum of its multiplicities over the Harris CM section. By `order_delta`, the selected order of $\delta$ is $H+2z$, with $z=0$ when Frobenius fixes the embedding. This follows by evaluating the geometric section determinant in the comparison closure and transferring its valuation to the rational Witt field.

For any frame change $w$ put
\[
 u=\varphi(w^{-1})\delta^{-1}w,\qquad v=w^{-1}(w^{-1})^*,
\]
where $\varphi$ acts on coefficients. Write $o$ for the section order. Then `returned_order` proves

* if the embedding is fixed, $o(u)=-H$,
* otherwise $o(u)+H+o(v)$ is even.

The norm is multiplicative and takes units to nonzero values. In the first case the order of $\varphi(w^{-1})$ equals that of $w^{-1}$ by equivariance and invariance of the Witt valuation. In the second case it is the order at the conjugate embedding, hence equals $o((w^{-1})^*)$ by the involution formula. Substitution gives $2(o((w^{-1})^*)-z)$ for the sum in the second case. The calculation keeps both factors of the change of frame in the ambient algebra.
