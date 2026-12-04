# Coefficients in a pullback of a supported Borel–Moore section

Let \(\ell\) be prime and let \(k\) be a field of prime characteristic
different from \(\ell\). All schemes are objects over \(\operatorname{Spec} k\)
that are separated and of finite type over \(k\) (locally of finite type and
quasi-compact). \(D(X)\) is the bounded constructible category of
weil-conjectures with \(\overline{\mathbf Q}_{\ell}\) coefficients, represented
by `Profinite.padicAlgClRingObj ℓ`. Write \(t^*\) for ordinary pullback,
\(K_X\) (`dualizingComplex' ℓ X`) for the dualizing complex, and
\(\pi_X : X \to \operatorname{Spec} k\) for the structure map.

## The normalized pullback comparison

Let \(t : V \to X\) and let \(H\) be a complex on the point. Suppose
\(\varphi : \pi_X^* H \cong K_X\) is an isomorphism and
\(\psi : \pi_V^* H \to K_V\) a morphism. `dualizingPullbackComparison`
is the morphism
\[
  t^* K_X \xrightarrow{t^* \varphi^{-1}} t^* \pi_X^* H \cong \pi_V^* H
  \xrightarrow{\psi} K_V,
\]
whose middle step is `upperStarFromPointIso`.

## Pulling back a supported section

Take a supported class \(\gamma : \mathbf 1_W \to z^! C\) with support map
\(z : W \to A\), a map \(F : X \to A\), and the pullback \(i : Z \to X\) of
\(z\) along \(F\), together with \(\rho : C \to \pi_A^* H\). The section
`supportedBorelMooreSection` (module `RelativeSupportedSpecialization`)
built with \(\varphi\) is a Borel–Moore section of \(Z\). Let
\(i' : Z' \to V\) be the pullback of \(i\) along \(t\).

`supportedBorelMooreSection_pullback` considers the transposed class of
that section, `supportedDualizingTranspose`. It is pulled back along the
square for \(t\) with `supportedClassPullback` and followed by
`dualizingPullbackComparison`. The resulting Borel–Moore section of
\(Z'\) is `supportedBorelMooreSection` for the pasted square
\(Z' \to V \to A\), built with the same \(\gamma\) and \(\rho\) and with \(\psi\)
on \(V\).

In the proof, the two copies of \(\varphi\) on \(X\) cancel. The remaining
morphism is an iterated `supportedClassPullbackFromPoint` of the original
transposed class. Its pasting law identifies it with the pullback along
the composite square.
