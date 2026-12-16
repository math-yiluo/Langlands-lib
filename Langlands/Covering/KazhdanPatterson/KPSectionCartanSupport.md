# Determinant classes and fixed central character

Let $t=\operatorname{diag}(a)$ in $\mathrm{GL}_r(F)$ over a nonarchimedean local field. The determinant class of $t$ consists of those $x$ for which $\det(x)/\det(t)$ is an integral unit. `HasKPCartanShift x t` means that some scalar multiple of $x$ belongs to this class.

`kpStarOrbitalMatch_cartan_of_compact` works in characteristic zero, with $r=m+1$, the Hilbert norm residue pairing or its inverse, a cocycle with the stated twisted diagonal restriction, a normalized integral splitting and compatible central characters. For this $a$, assume the Hecke orbital identity for the two compact tests at all $x$ in the determinant class of $t$ with $x^n$ regular semisimple. The ordinary test is the half modulus times the compact double-coset indicator at $t$. The covered one is `kpSectionCoverCartanTest` at $a$. Then the corresponding spherical basis functions with fixed central characters satisfy `KPStarOrbitalMatch` at all $x$ with regular semisimple $n$th power.

The support calculation extends the unit case of `KPUnitOrbitalSupport` and `KPIntegralUnitNormalization`. A nonzero ordinary basis value at a conjugate of $x$ gives a shift by the inverse of the central factor. On the cover, write $y=\det(x)/\det(t)$. A nonzero value at a lift of a conjugate of $x^n$ implies
\[
 y^n=u a_0^r, \qquad v^n=a_0^{r-1+2rc}
\]
for an integral unit $u$, a projected central scalar $a_0$, and some $v$ by `cover_mem_center_iff_scalar_power`. Taking $s=v/y^{2c+1}$ gives $s^n a_0=u^{-(2c+1)}$. Thus $(s^r y)^n$ is a unit and so is $s^r y$. In the absence of a shift both integrands vanish.

On the determinant class, any central scalar occurring in the double coset has unit $r$th power, hence is integral and invertible. On the cover its lift differs from the integral splitting by a kernel element. Among kernel translates of a given point, at most one belongs to the lifted compact double coset, by faithfulness of the coefficient character and the nonzero half modulus. This gives the unaveraged anti-genuine sum in `IsSphericalCosetFunction.eq_cover_compact_cartan`. The compact orbital identity therefore applies directly after shifting. `kpRegularStarScalarLaw` identifies the shift of the star and `kpHeckeIntegralIdentity_of_scalar_mul` removes the translation using compatibility of the characters.
