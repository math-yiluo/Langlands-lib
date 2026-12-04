# Open restriction of relative classes

Let \(\ell\) be prime and let \(k\) be a field of prime characteristic
different from \(\ell\). All schemes are objects over \(\operatorname{Spec} k\)
that are separated and of finite type over \(k\) (locally of finite type and
quasi-compact). \(D(X)\) is the bounded constructible category of
weil-conjectures with \(\overline{\mathbf Q}_{\ell}\) coefficients, represented
by `Profinite.padicAlgClRingObj ℓ`. Write \(f^*\), \(f^!\) and \(\mathbf 1_X\) for
ordinary pullback, exceptional inverse image and the unit.

## The open-purity unit

For an open immersion \(j : W \to X\), weil-conjectures identifies
\(j^!\) with \(j^*\). `openUnitClass j` is the morphism
\[
  \mathbf 1_W \cong j^* \mathbf 1_X \cong j^! \mathbf 1_X ,
\]
the unit isomorphism `pullbackUnitIso` of the monoidal pullback followed by the inverse of
that identification. `openUnitIso_inv` shows that it is the inverse of the open-purity
isomorphism \(j^! \mathbf 1_X \cong \mathbf 1_W\) of weil-conjectures. This
holds by definition.

`pullbackRelativeClass_openUnitClass`: in a cartesian square of
open immersions \(j : W \to X\), \(j' : W' \to X'\) over \(g : X' \to X\), the
base change `pullbackRelativeClass` of `openUnitClass j` is `openUnitClass j'`
followed by \(j'^!\) of the unit isomorphism \(\mathbf 1_{X'} \cong g^* \mathbf 1_X\). The proof
expresses exceptional base change for open immersions through the square of
ordinary pullbacks. It does so with the formula for exceptional base change of
transported adjunctions, and then uses coherence of the pullback units.

## Restriction of relative classes

For a class \(\gamma : \mathbf 1_X \to f^! C\) relative to \(f : X \to T\),
`restrictRelativeClass j f γ` is the class
\[
  \mathbf 1_W \to j^! \mathbf 1_X \xrightarrow{j^! \gamma} j^! f^! C
  \cong (f \circ j)^! C
\]
relative to \(f \circ j\). Its first step is `openUnitClass j`.

- `pullback_restrictRelativeClass`: restriction commutes with cartesian base
  change along \(a : T' \to T\). Its proof applies the vertical pasting law and
  naturality of `pullbackRelativeClass`, together with
  `pullbackRelativeClass_openUnitClass`.
- `relativeFibreSection_restrictOpen`: let \(a\) be a rational point of \(T\),
  and let \(X'\) and \(W'\) be the fibres of \(X\) and \(W\) over \(a\). The
  fibre section of the restricted class is the restriction along
  \(j' : W' \to X'\) of the Borel–Moore section `relativeFibreSection` of
  \(\gamma\). The restriction is `BorelMooreSection.restrict` of weil-conjectures. The proof
  uses `relativeFibreSection_paste_vert` (module
  `RelativeSupportedSpecialization`), `pullback_restrictRelativeClass` and
  `openUnitIso_inv`.
