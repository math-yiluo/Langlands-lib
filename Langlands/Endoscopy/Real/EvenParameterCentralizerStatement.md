# Centralizers of even orthogonal parameters

Use the even orthogonal space of `Langlands.Endoscopy.EvenOrthogonal`
with $m$ hyperbolic planes and the binary plane of discriminant parameter
$d$ over a characteristic-zero field $F$. Write $O$ and $SO$ for `full m d`
and `special m d`, and $e$ for the reflection `epsilon m d`. An arbitrary
homomorphism $\rho:\Gamma\to O$ specifies the orthogonal image under
consideration. In particular its values may have determinant $-1$.

The groups `fullParameterCentralizer` and `specialParameterCentralizer`
are $C=Z_O(\rho)$ and $K=Z_{SO}(\rho)$. `parameterComponent` is the map
$q:C\to\mathbf Z^\times$ obtained from the second coordinate of the inverse
of `assemble`, the isomorphism $(h,s)\mapsto h\,\mathrm{component}(s)$.
The condition `HasStableOrthogonalClass` means that $e\rho e^{-1}$ is
$SO$-conjugate to $\rho$.

`EvenParameterCentralizerStatement` asserts that $q$ equals the determinant
after mapping the sign into $F$, that $K$ identifies with $\ker q$ by
retaining the underlying isometry, and that $q$ is onto precisely under
the stability condition. Indeed, a conjugating element $h$ as in that
condition is equivalent to a lift $he\in C$ of $-1$. If $K$ is finite,
then $C$ is finite abelian of exponent dividing two. Under both finiteness
and stability every complex character of $\ker q$ extends to $C$, and any
two extensions differ by a unique twist through $q$.

This is the centralizer argument in AGIKMS (arXiv:2410.13504v3), Appendix
E.1, pp. 195–197, for a supplied orthogonal image. The abelian assertion
can also be obtained by the Cayley transform of a skew-adjoint endomorphism
as in `FiniteIsometryCentralizerStatement`. The extension conclusion is in
the form used by `ComponentCharacterExtensionStatement`. For a real discrete
parameter the application requires the orthogonal realization of the dual
action over $\mathbf C$ and finiteness of the special centralizer. Construction
of the parameter and identification of refined packet labels are separate.
