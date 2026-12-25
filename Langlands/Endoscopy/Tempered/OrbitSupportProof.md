# Local tests and the support of an orbital integral

`Langlands.Endoscopy.Tempered.orbitSupport` proves `OrbitSupportStatement`.
Write $p(Hg)=g^{-1}x$ for the continuous orbit map. The characteristic
function of any compact open set $V$ pulls back to the characteristic
function of $p^{-1}V$. Its integrability gives $\nu(p^{-1}V)<\infty$.
Compact open neighborhoods thus give local finiteness of $p_*\nu$, hence
finiteness on compact sets.

Inside any neighborhood of an orbit point choose such a $V$ containing
that point. Its inverse image is nonempty and open. By
`IsCompatible.isOpenPosMeasure`, this set has positive measure. The
indicator divided by its orbital integral is the desired test of value
one. Every orbit point must therefore belong to the support, since a test
supported off the support has value zero. Closedness gives the same
inclusion for the orbit closure. In the other direction, any test zero
on the orbit closure pulls back to zero, which proves both the
annihilator condition and the reverse inclusion for the support.

Finally $g\cdot p(Ha)=p(Hag^{-1})$. Right translation by $g^{-1}$
preserves the compatible measure, so the pushforward by $g$ fixes the
distribution.
