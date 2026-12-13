# From a nonzero twisted factor to an integral virtual realization

`HarrisKottwitzRegularVirtualCountStatement` states the translation needed
for a single regular summand of `HarrisKottwitzRegularPointCountStatement`.
First it gives admissibility and a lattice from the nonzero local factor.
Then, given virtual occurrence for that same triple, it gives a realizing
object in the image of the reference correction which has an integral
model. This order lets one apply the occurrence theorem without assuming
any integral realization in advance.

## Which triple and which Frobenius

Use the division hypothesis, the unramified prime, the integral PEL datum
`Dat` and the chart whose level agrees with the specified hyperspecial
level. As in the regular count, take the embedding \(\theta\circ c\) with
\(c\) complex conjugation and the resulting Harris place \(v\). With
\(f\) the local degree of the Hodge function and \(j>0\), use the test datum
`T` at `jReflex = inertiaDegree v * j / f`. The statement requires the
exact equalities
\[
 r=f\,j_{\rm Reflex}=f_v j=
 \operatorname{frobeniusExponent}(\kappa(v))j,
\]
where \(f_v\) is the inertia degree. In particular the integer division
must be justified. `t` is `tripleRepresentative D C T a.val` for the
count's `a : frobeniusRegularEllipticClasses T`. The norm in its matching
condition must agree with `T.norm t.delta` at this same period.

In the ordinary algebra convention a group element \(g\) represents
right multiplication by \(g^{-1}\), i.e. the opposite element of
\(g^{-1}\). Thus the classical away entry represents inverse virtual
Frobenius and virtual Frobenius acts on the right by `t.away`. The same
inversion applies to the away Hecke transporter. At \(p\) the operator is
\(\Phi(z)=\sigma(z)\delta^{-1}\) with arithmetic \(\sigma\), so its
\(r\)-th iterate acts on the unramified space on the right by the inverse
of the ordered norm \(\delta\sigma(\delta)\cdots\sigma^{r-1}(\delta)\).
See JAMS §14, pp. 418–419 and §16, pp. 429–433.

## From the test function to the lattice

`VirtualCountContributes` is nonvanishing of the twisted orbital integral
in `RegularTripleOrbitalData.term`, with its actual quotient measure at
`δ = t.delta` and `complexHeckeFunction T.phi`. This local implication
needs neither a nonzero away integral nor a nonzero coefficient trace.
`VirtualCountPosition` asks for a point of the support and a related
lattice frame. Write \(a_p\) for `T.representative` and \(K_r\) for
`T.extensionSubgroup`. The first equation is
\[
 y^{-1}\delta\sigma(y)=k a_p l,\qquad k,l\in K_r.
\]
Setting \(x=\delta\sigma(y)\) gives
\(x^{-1}\delta\sigma(x)=\sigma(k)\sigma(a_p)\sigma(l)\).
The statement includes membership of both shifted factors in \(K_r\).
The shift is essential because \(\Phi\Lambda/\Lambda\) corresponds to
\(\sigma\operatorname{Lie}(B)\). The determinant condition belongs on
\(\sigma^{-1}(\Phi\Lambda/\Lambda)\) (JAMS pp. 431–432).

`virtualCountLattice` extends the given lattice to the integers of the
unramified field \(J\) by taking the span of its image and translates by
right multiplication by \(x^{-1}\). `VirtualLatticeBounds` requires finite
generation, full span, stability under the left order action, self-duality
for a nonzero multiple of the PEL form, and
\(\Lambda\subseteq\Phi\Lambda\subseteq p^{-1}\Lambda\).

The parallel conclusion `VirtualAdmissible` supplies the exact inputs of
`HarrisKottwitzRegularVirtualOccurrenceStatement`. Its proof would take
regularity and matching from the class, obtain the positive multiplier
\(p^r c_0\) from ellipticity and the norm valuation, and check the
cocharacter coinvariants using the double coset. The auxiliary vanishing
used for the invariant is Inventiones Lemma 2, p. 658. See
`HarrisKottwitzRegularVirtualOccurrence` for the individual conditions of
JAMS Lemma 18.1, pp. 437–440.

## Integral realization and the checked application

`VirtualDatum.HasIntegralModel` asks for a `HarrisKottwitzPrimeLocalTuple`
`B` on the geometric trait fibre, so the full Lie determinant condition
is imposed on the integral object. There is a `PrimeToPIso` from the
arithmetic pullback at \(j\) to `B` with the virtual scalar. The base map
must equal the \(r\)-fold prime Frobenius. A rational isomorphism to `Y`
intertwines `virtualFrobeniusP` with the virtual Frobenius and intertwines
the rational actions. It pulls back the polarization of `Y` to a nonzero
rational multiple of that of `B`.

The conclusion retains `Y.Realizes`, its Dieudonné comparison, and
`Z.ChangedBy` for the same `Y`. It asserts existence of such a witness.
It neither prescribes an integral model on the initial reference nor
identifies the integral module of `B` with every possible lattice frame.
A proof still needs the passage from the chart subgroup to the stabilizer
over the extension, the double coset determinant calculation and integral
realization by isogeny, including the comparison of the tangent space
with the lattice quotient. The classification and orbital count in JAMS
§§16, 19 and Inventiones §5 lie beyond this implication.

With `translate` a proof of the count translation, `hI` the nonvanishing
hypothesis and `occ` the occurrence theorem specialized to `t`, Lean
checked the following application giving
`∃ Y : VirtualDatum C P v (f * jReflex), Y.HasIntegralModel Dat j`.

```lean
  obtain ⟨_, _, _, _, hadm, finish⟩ :=
    translate hD p hun hAway Dat Kp c hlevel θ j hj T μaway μp a I hI
  obtain ⟨Y, _, _, _, _, _, hY⟩ := finish (occ hD hadm)
  exact ⟨Y, hY⟩
```

Sources are R. Kottwitz, *Points on some Shimura varieties over finite
fields*, JAMS 5 (1992), §14 pp. 418–419, §16 pp. 429–433, §18 pp. 437–440,
§19 pp. 440–442,
`kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`,
and *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), pp. 658, 661–662,
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
