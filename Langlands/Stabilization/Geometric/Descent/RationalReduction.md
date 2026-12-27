# A criterion for rational descent with central data

`RationalReductionStatement` gives sufficient conditions for (2.8)
in James Arthur, *A stable trace formula II. Global descent formulas*,
Corollary 2.2(a), pp. 25–26. The rational calculation here uses
ordinary descent (1.4), the elliptic recursion of *A stable trace
formula I. General expansions*, §7, and the noncentral argument of
II, §2. Arthur gives the details for the stable case of the corollary.

## Formula

For every admissible \(\gamma_S\) in the full extended elliptic
ordinary set and every indicated measured Jordan system, the conclusion
is finite support of the weighted summands and the equality

\[
 a^{G,\mathcal E}_{\rm ell}(\gamma_S)=
 \sum_{c\mapsto c_S} i^{\bar G}(S,c)
 \left|\bar G_{c,+}(F)/\bar G_c(F)\right|^{-1}
 \sum_{\dot\alpha} a^{G_c,\mathcal E}_{\rm ell}(\dot\alpha).
\]

The outer index consists of rational semisimple classes in the quotient
with the prescribed localization. The inner index is the finite
unipotent orbit determined by the ordinary Jordan correspondence.
The denominator is the order of the quotient of rational points,
including when the action on the labels has a kernel. The indicator
uses the image levels outside \(S\). The measured systems retain the
raw ordinary projection, the compatible rows, the component and orbit
normalizations and the inherited levels. Empty fibres give zero.

## Inputs and scope

The statement is at a fixed finite \(S\) over a number field. It takes
a solution of the §7 recursion, a central extension \(H\to G\) with the
data of `ZExtensionReduction`, the preimage central character and
`CharacterReduction` on \(H\). It takes the named invariant Levi and
descendant dimension statements. The induction hypothesis is the one
of II, p. 15 for \(G\), with equality of derived dimensions along the
extension and coverage of the strictly smaller cases.

For non-quasi-split \(G\) it requires the Levi trace system and the
projection data of `StrictReduction`. These include the invariant
period (2.5), local variation and simultaneous interpolation on
exceptional test pairs. On the extension with simply connected derived
group and trivial central data it takes measured (1.8) for the admissible
extended elliptic labels. This criterion does not require (1.9) or
the vanishing assertion of Theorem 1.1. For quasi-split \(G\) the
normalization (7.4) is available at the ambient group.

At a central semisimple part `MeasuredSystem.CentralData` is also
required. For quasi-split \(G\) this asks for quasi-split descendant
presentations. Otherwise it asks for bounded global part and central
lifting properties and, at contributing classes, the central translation,
invariant form and matching germ data of `RationalAtCentre`. The
criterion leaves construction of the inputs and their eventual validity
for large \(S\) separate.
