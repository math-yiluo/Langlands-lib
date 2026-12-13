# Local scalars and multipliers in the Harris Tate frame

`primeFrameFieldEquiv` identifies the completion of the rationals at a finite
place $v$ with the $p$-adic field for the corresponding prime $p$, as rational
algebras. `localFrameToPrimeEquiv_smul` shows that the rational local frame
respects this change of scalars. The equality on pure tensors follows from
the formula for the local frame, and additivity extends it to all vectors.

Suppose $\gamma$ translates a Weil frame $\eta$ by the opposite adelic
point $u$. If $\gamma^{-1}$ acts by the $q$-th power on every group of
$p$-power roots of unity at an algebraically closed point of characteristic
zero, `cmHarrisPrimeTateFrame_inv_multiplier` identifies the multiplier of
$u_{\mathrm{unop}}^{-1}$ at $v$ with $q$.

Indeed, inverse monodromy on the frame is right multiplication by
$\delta=u_{\mathrm{unop}}^{-1}$. Write $a$ for its adelic multiplier and
$t$ for the trivialization of the Tate twist supplied by the frame. The
nondegenerate rational form attains one since the algebra has positive
dimension. Evaluate equivariance of the Weil pairing on the scalar extensions
of such a pair. The similitude equation then says that inverse monodromy sends
$t(1)$ to $t(a)$. By adelic linearity it acts by $a$ on the whole twist.
`local_multiplier_of_twistExponent` now gives the claimed equality at $v$.
