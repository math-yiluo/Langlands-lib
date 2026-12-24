# Cancellation in the Whittaker product

`Langlands.Endoscopy.TransferFactor.Global.globalWhittaker` proves
`GlobalWhittakerStatement` with its arithmetic, geometric and transfer
factor premises. The scalar convention is that of Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, §5.3, pp. 63–65:
$\Delta_\lambda=\epsilon_L(V,\psi)\Delta_0$ with
$V=X^*(T_G)_\mathbb C-X^*(T_H)_\mathbb C$, encoded by
`WhittakerData.epsilon` as the quotient of the root numbers of the two
tori.

## Premises

The proof uses only the hypotheses of the statement. Each premise is a
proposition stated, and not proved, in the module named here; this file
proves the statement from them and does not prove them.

- `GlobalTorusTateNakayamaStatement`, stated in
  `Langlands.Stabilization.Elliptic.AdelicTorusDuality`.
- `TorusLocalizationStatement`, stated in
  `Langlands.Endoscopy.TransferFactor.TorusLocalization`.
- `AdelicTorusNaturalityStatement` and `AdelicPairingStatement`, stated in
  `Langlands.Endoscopy.TransferFactor.AdelicPairingStatement`.
- `TorusVariationVanishingStatement` and `AdelicIndependenceStatement`,
  stated in `Langlands.Endoscopy.TransferFactor.AdelicIndependenceStatement`.
- `AdelicOrbitStatement`, stated in
  `Langlands.Endoscopy.TransferFactor.AdelicOrbitStatement`.
- `Langlands.Endoscopy.TransferFactor.Global.RootProductStatement`, stated in
  `Langlands.Endoscopy.TransferFactor.RootProductStatement`.
- `TorusProductStatement`, stated in
  `Langlands.Endoscopy.TransferFactor.TorusProductStatement`.
- `GlobalProductStatement`, stated in
  `Langlands.Endoscopy.TransferFactor.GlobalProductStatement`.
- `HasArtinProduct`, the arithmetic hypothesis on the family of root
  numbers, defined in `Langlands.Endoscopy.TransferFactor.GlobalWhittaker`.

The proof applies `TorusLocalizationStatement`, `AdelicIndependenceStatement`
(to the Tate–Nakayama, naturality, variation and orbit premises) and
`GlobalProductStatement` (to the nine other premises) directly; `AdelicPairingStatement`,
`RootProductStatement` and `TorusProductStatement` enter only through
`GlobalProductStatement`.

## Route

First apply `HasArtinProduct` to the tori `E.dG.torus` and `E.dH.torus`
of the two pinnings, which split over the algebraic closure, using the
additive character `w.ψ` of the Whittaker datum, trivial on the number
field by `w.onField`. Taking the quotient gives finite multiplicative
support and product one for the multiplier `w.epsilon ε`, that is, for
$\epsilon_L(X^*(T_G)_\mathbb C-X^*(T_H)_\mathbb C,\psi_v)$. This is the
first conclusion, and the root number step of Kaletha, *Global rigid
inner forms and multiplicities of discrete automorphic representations*,
§4.4, proof of Proposition 4.4.1, PDF p. 66.

For the second conclusion fix an adelic image $\delta$ and take the
presentation in `IsWhittakerFamily`: pair data `a`, local classes `x` and
local pairing values $z_v$. The first conclusion of
`GlobalProductStatement` gives finite support and product one for
$A_v=\Delta_I\Delta_{II}\Delta_2\Delta_{IV}$, the function `a.part`.
`TorusLocalizationStatement`, applied on the simply connected preimage
torus to the assembled classes, gives finite support of $z$ and shows
that $\prod_v z_v$ is the adelic torus value of the class `a.y` at
`a.κ` (`HasAdelicTorusValue`). Hence $\prod_v z_v$ is a witness for `HasDValue`, and the
uniqueness in the first conclusion of `AdelicIndependenceStatement`
(through `d_eq`) identifies its complex value with $d(\gamma_H,\delta)$.

The rational torus image of `a` gives a reference pair: its diagonal
image is conjugate to itself by one, by the compatibility
`w.diagonal_eq` of the twisted points with the diagonal in the
quasi-split presentation. The fourth and fifth conclusions of
`AdelicIndependenceStatement` give $d=1$ at this reference and
$\Delta_{\mathbb A}=$ `deltaWith` at it, so
$\Delta_{\mathbb A}(\gamma_H,\delta)=1/d(\gamma_H,\delta)$. These are the
two roles of the reference in Langlands–Shelstad, *On the definition of
transfer factors*, §§6.3–6.4.

At finite places `finite_whittaker_eq` evaluates the local factor; at
infinite places the family hypothesis gives it directly. Thus the local
value is $\epsilon_v\,(A_v/z_v)$ at every place. Transporting the finite
products of units to $\mathbb C$ and distributing multiplication and
division over finite products gives finite multiplicative support and
product $1\cdot 1/\prod_v z_v=1/d(\gamma_H,\delta)$, the required adelic
factor.
