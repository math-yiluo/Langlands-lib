# The contribution of a parameter on the irreducible spectrum

`HeckeParameterSliceStatement` identifies the ambient form in the
comparison at \(\psi\) with the trace of a restriction of the original
coefficient vector. The form is the one in Arthur, *The Endoscopic
Classification of Representations*, §3.3, pp. 142–144, (3.3.11)–(3.3.14).
For unitary groups compare Mok, arXiv:1206.0882v5, §4.3, pp. 92–94.
The restriction is an internal deduction for the semi-finite expansion
of Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.5.3, pp. 1207–1208, and the comparison on pairs
in X.8.1 (2), p. 1241.

## Inputs

Take a twisted endoscopic family with coefficients \(d\), an ambient
adelic spectrum \(S\), a parameter map \(\Phi\), an automorphic model
\(O\) and an expansion \(Y\) as in [HeckeOffImage](HeckeOffImage.md).
The first assertion assumes semi-finiteness and this expansion. In
particular it uses the alignment and spectral identity on pairs, the
general linear hypotheses of [HeckeSpectralImage](HeckeSpectralImage.md),
realization by forms for the nonzero terms, the test chart and the
regrouping of the shell traces giving the level and class forms.

The second assertion starts with `ComparisonData` and any `Comparison`
on those data. Given the spectral identity on pairs and `ParameterData`,
there is an expansion satisfying both `AtParameters` of
[HeckeFromMWParameters](HeckeFromMWParameters.md) and the conclusions
below. This uses the original comparison's test equivalence, radius
forms and level parts. The discrete model realization gives
semi-finiteness. The hypotheses on blocks, rigidity, duality, separation
and highest weights are general linear classification inputs. Realization
by forms belongs to the trace formula inputs. No same-degree local packet
exhaustion or uniqueness above a class at fixed level is required.

## Selecting the constituents

`Reads Φ S i ψ` means that at some level \(V\) containing the base the
representation at \(i\) has a spherical label realized by a compatible
family of global class \(c(\psi)\). Define
\[
  d_\psi(i)=
  \begin{cases}
    d(i)&\text{if the representation at }i\text{ reads }\psi,\\
    0&\text{otherwise}.
  \end{cases}
\]
This is `coeff Φ S d ψ`. Every index with \(d(i)\ne 0\) reads exactly
one parameter, and the imaginary size of its infinitesimal character
is \(t(\psi)\).

For existence, lift a nonzero core vector through the automorphic
subquotient. Its lift has finite level, so the vector is unramified
off some enlargement of the base. The corresponding nonzero pair
has a compatible family by the transfer and central character
comparisons. The pair image and weight results give the parameter
and radius. For uniqueness the isobaric hypothesis gives one block
sum for the given constituent at all levels. Rigidity identifies
the blocks of each parameter read on that constituent with this sum.

Thus, at any level containing the base and for any compatible family
\(a\) realizing \(c^V\), restriction gives the **whole** pair vector
at \((\nu,c^V)\) if the class of \(a\) is \(c(\psi)\), and zero otherwise.
At each fixed infinitesimal character the traces for \(d_\psi\) sum
over \(\psi\) to the original trace there. Indeed the original trace at
that character has finite support on the given test, and each nonzero
term contributes to just one parameter.

## Trace and convergence

Write \(I_\psi=\Phi.\mathrm{form}\ \mathrm{id}\ Y.W\ \psi\).
On a level test \(f\) the sum over
\(\{\,\nu:\|\operatorname{Im}\nu\|=t(\psi)\,\}\times\{c^V\}\), with
the second factor ranging over all outside characters, of the pair
traces for \(d_\psi\) has sum \(I_\psi(f)\). The proof uses the two
successive maps of finitely supported functions from displayed pairs
to families and then to classes. The coefficient of \(c(\psi)\)
sums the full fibre. The pair comparison above identifies each summand,
and completeness of the display forces zero outside it.

Summing first over the outside characters uses left invariance of
the level test and the finite support at fixed types. The remaining
trace is supported on the prescribed radius. Every Hecke test occurs at
some such level, so on every test
\[
   S.\mathrm{trace}(d_\psi)(Y.e(f))=I_\psi(f).
\]
The restricted vector is semi-finite. The type bounds and finiteness
properties follow by inclusion of supports, and absolute summability
over infinitesimal characters follows from the unordered sum just
proved and surjectivity of the test equivalence. The decomposition
over parameters at fixed infinitesimal character makes no interchange
claim for the two unrestricted sums.
