# Comparing independently normalized Jacquet cells

The window criterion in `CellGallery` leaves a comparison of two endpoint values. `ordinary_iff_ratios` and `exceptional_iff_ratios` express this comparison using the inducing functionals, character values, representatives and Haar volumes. The Jacquet line for the specified endpoints may use a different compact subgroup from the gallery.

## Computation

`JacquetCell.Reads` is the value formula on a compact open piece where the character is constant. `Continues.reads` takes any flat lift of the given section. On the support its value is fixed by compact restriction. Off the support, vanishing propagates by Iwasawa decomposition and parabolic covariance. Thus the integrand is an indicator times a constant, and analytic continuation gives the same formula at zero.

Write $W$ for the chamber window, $v$ for its seed and $\ell$ for the chamber inducing form. Let $d$ be the external cell with long representative $d_0$, measure $\mu_d$ and inducing form $\omega$. A `WindowChange` gives coordinates $e$ from its integration domain to the chamber domain with

$$r^{-1}d_0^{-1}n=p\,c_0^{-1} e(n),$$

where $r$ translates the section, $p$ belongs to the chamber parabolic and $c_0$ is the chamber long representative. The translated points $d_0^{-1}n$ for $n\in e^{-1}W$ lie in the external compact subgroup and the character there has constant value $\zeta$ on $n$. By covariance the translated normalized window has external value

$$\frac{\mu_d(e^{-1}W)\,\omega(\delta^{1/2}(p)\pi_0(\operatorname{pr}_M p)v)\,\zeta^{-1}}
{\mu_c(W)\,\ell(v)}.$$

`ratio_one` applies when volumes agree and the inducing value includes the compensating phase. `recenter` constructs the change for equal integration subgroups and a common compact model when $r,p$ are compact and the long representatives satisfy the displayed relation with $e(n)=un$. In this case $\zeta=\chi(u)^{-1}$ and `recenter_volume` removes the left translation from the volume by Haar invariance.

## Application

Under the hypotheses of `CellGallery`, including its ordered scalar computations, the ordinary equation is equivalent to equality of the two ratios with $r=1$ at the source and $r=w$ at the target. For the residual Jacquet line the source uses $r=\epsilon$ and the target uses the original self-lift. `Conjugator.target_continues` identifies the target integral in that model. The exceptional comparison therefore retains $L(\epsilon)$ on the source. The result does not assume that either individual ratio is one.

This calculation is derived for AGIKMS v3 (arXiv:2410.13504), §§1.7–1.8, Theorem 1.8.1 and the representative and measure comparisons of §§2.1–2.3. The gallery uses the base conductor and the (S1′) convention of revised §2.6, with opposite character in the inverse Weyl constant and the gamma factors. The (S2′) constant uses the original character. The change of window itself is independent of that choice.
