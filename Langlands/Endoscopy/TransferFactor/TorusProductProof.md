# Proof of the two torus product formulas

`Langlands.Endoscopy.TransferFactor.Global.torusProduct` proves
`TorusProductStatement` in its universes `u` and `w`, following Langlands
and Shelstad, *On the definition of transfer factors*,
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, proof
of Theorem 6.4.A, PDF pp. 48–49, cases $(\Delta_I)$ and $(\Delta_2)$. The
source computes
$$\prod_v\Delta_I^{(v)}=\prod_v\langle\lambda_v,s_{T,v}\rangle
=\Bigl\langle\operatorname{image}\sum_v\lambda_v,\,s_T\Bigr\rangle=1,
\qquad
\prod_v\Delta_2^{(v)}=\prod_v\langle a_v,\gamma\rangle=\langle a,\gamma\rangle=1,$$
the first because the image of $\sum_v\lambda_v(T_{sc})$ in
$H^1(\Gamma,T_{sc}(L)\backslash T_{sc}(\mathbb A_L))$ is trivial, the second
because $\gamma\in T(F)$. The normalizations of the pairings, the local
images and the Weil parameters are those of the statement and its
Markdown page.

The two premises of the statement enter as hypotheses of the theorem:
`Langlands.Stabilization.Elliptic.GlobalTorusTateNakayamaStatement`, stated
in the module `Langlands.Stabilization.Elliptic.AdelicTorusDuality`, and
`Langlands.Endoscopy.TransferFactor.Global.TorusLocalizationStatement`,
stated in the module `Langlands.Endoscopy.TransferFactor.TorusLocalization`.
This file proves neither of them.

## The splitting term

For $\Delta_I$, `assembled_diagonal` works for every torus class $c$: it
proves `IsAssembled T i 1 (fun v => localizeTorusH1 T v (i v) c)`. Take
a locally constant cocycle $z$ representing the global class and compose
it with `geometricDiagonal`, the map to the geometric adelic points. This
is a cocycle since the diagonal intertwines the two Galois actions. Its
projection modulo the diagonal points is represented by the constant
cocycle $1$, whose class is the trivial class. By the tensor product
identity for the composite of the lift with the first inclusion
(`component_diagonal`), each local component of the composite coincides
with the local cocycle used by `localizeTorusH1`.

In `torusProduct`, the global class of `IsDeltaIFamily` lives on the torus
`a.scTorus`, which is a torus by `a.scPreimage_isTorus`. Applied to the
assembled family above, `TorusLocalizationStatement` gives finite
multiplicative support of $d$ and identifies $\prod_v d_v$ with the
adelic value `HasAdelicTorusValue` of the trivial class at $\kappa$.
`GlobalTorusTateNakayamaStatement` expresses `HasAdelicTorusValue` by a
group isomorphism $e$; as $e(1)=1$, the product is $1$.

## The Weil term

For $\Delta_2$, `WeilPairings.Automorphic` applied to the diagonal image
of $t$ gives finite multiplicative support and product
$\chi(\operatorname{diag}t)=1$ for the family
$v\mapsto\langle c|_{W_v},(\operatorname{diag}t)_v\rangle$. It remains to
identify this family with $d$ place by place.

- `projected_rational`: projecting the diagonal point to $v$ is scalar
  extension to $F_v$, by compatibility of the algebra maps
  $F\to\mathbb A_F\to F_v$.
- `coboundary_cocycle`: the coboundary $w\mapsto w(b)\,b^{-1}$ is a
  cocycle. Evaluated on a cocharacter, the inverse action reverses a
  product and the two intermediate values cancel.
- The restriction $c\circ\mathrm{loc}_v$ of the global cocycle is itself a
  cocycle.

Since `IsTorusPairing` is multiplicative on cocycles and trivial on
coboundaries, each local value $d_v=\langle a_v,t\rangle$ with
$a_v=(c\circ\mathrm{loc}_v)\cdot(w\mapsto w(b)\,b^{-1})$ equals the
corresponding factor $\langle c\circ\mathrm{loc}_v,(\operatorname{diag}t)_v\rangle$.
