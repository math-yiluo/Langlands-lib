# Continuing the two reflection operators

`reflectedDenominators` proves `ReflectedDenominatorsStatement`. Write $D$ for
the inducing parabolic, $w$ for the chosen lift and $Q=w^{-1}Dw$ for its
pullback. The proof combines the compact denominator of Waldspurger IV.1,
pp. 277–278, with the translation by the representative in AGIKMS §A.6,
p. 151. It uses the connected point model only through `pointIntegralBridge`.

## From one evaluation to the full group

The bridge gives an entire denominator $d$ nonvanishing on $\Re s>C$ and
linear maps $L_s$ on the compact picture with entire scalar evaluations.
For a section $f$ at $s$, put

$$F_s(f,x)=L_s\bigl(\operatorname{picture}_s(I_s(x)f)\bigr),$$

where $I_s(x)$ acts by right translation. Applying the integral identity at
one to $I_s(x)f$ gives the same-Levi integral at $x$ with value
$d(s)^{-1}F_s(f,x)$ on the half-plane. This works at every point of the
ambient group, including points in other components.

For a fixed input at zero, transport it by `chart 0 s`. The compact picture
of its translate is a finite sum of fixed vectors with regular coefficients
in the unramified character, by `isPolynomialOperatorOn_compactTranslate`.
If the inducing space is nonzero, applying `IsLine` to a nonzero vector
and cancelling its image under a Levi element gives
$\chi_s(m)=\exp(s a(m))\chi_0(m)$. Thus `PointIntegral.regular` makes each
coefficient entire on the line. Linearity of $L_s$ gives weak entireness
of $F_s$ on these transported inputs. On the zero space the claim is immediate.

## Covariance and the two quotient measures

To obtain target covariance on the half-plane, `covariant` transfers the
weak integral to the Plancherel quotient using the map in `ReflectionMeasure`.
The formula on representatives identifies the integrands. Measure preservation
transfers both integrability and each scalar integral. After changing the
normalized induction model, `operator_target_covariant` and `operator_eq`
give the required covariance, which `normalized_covariant_iff_levi` converts
back to the pullback model.

Cancel $d(s)^{-1}$ and continue the covariance of $F_s$ by
`PointIntegral.extend`. For each $p\in Q$, the target inducing action at $p$
is a fixed linear map times the exponential at the Levi projection of $p$.
Hence both sides have entire evaluations against every linear form. Transport
an arbitrary section back to zero to specialize the continued identity.
Right translation gives equivariance and preserves a smooth input's open
stabilizer in the output. This constructs an intertwiner $J_s$ with values
$d(s)^{-1}F_s(f,x)$ for all $s$, using the total field inverse.

The second change of measure uses the inverse of the quotient homeomorphism
carrying $\nu$ to $\rho$. On representatives it sends the class of $y$ to
that of $w^{-1}yw$. Applied to the same-Levi integral at $w^{-1}x$, it gives
the Weyl integral at $x$. Thus $L(w)J_s$ realizes the Weyl integral on the
same half-plane.

## Normalization and uniformity

Take $R_s=m(s)L(w)J_s$ and set $B_s(D,Q)=m_A(s)J_s$, extending by zero at
all other ordered pairs. The normalized operator then has multiplier
$\kappa m_A$ on $L(w)J_s$. For either multiplier $c/b$, the denominator
$d b$ clears all compact evaluations. Off its zeros the cleared evaluation
at $k$ against $\ell$ equals $c(s)\ell(F_s(f_s,w^{-1}k))$ for the transported
input $f_s$. This expression is entire. The identity theorem shows that
products of nontrivial entire denominators remain nontrivial.

`Series.clearedCoefficients` now yields meromorphy for each family. Intersect
the two eventual statements before choosing the flat section, point or linear
form to obtain one punctured neighbourhood of zero for both families.

The auxiliary `gradedEntireQuotients` specializes the scalar hypotheses
assuming `ArthurMultipliersStatement`. Its common denominator and two
numerators give `EntireQuotient` for `gradedMultiplier` and `arthurSameLevi`.
The entire factor `arthurLeft` takes denominator one. The construction makes
no claim about the value of a continued operator at a removable singularity.
