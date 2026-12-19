# From semisimple class shifts to the weighted identity on local duals

`Langlands.Endoscopy.Weighted.Unramified.semisimpleExtension` proves
[`SemisimpleExtensionStatement`](SemisimpleExtension.md). It is
`semisimpleExtension_of` applied to the proofs
`Langlands.Endoscopy.Weighted.shiftTransport` of
[`ShiftTransportStatement`](ShiftTransport.md) (module
[`ShiftTransportProof`](ShiftTransportProof.md)),
`Langlands.Endoscopy.Weighted.shiftCentralizer` of
[`ShiftCentralizerStatement`](ShiftCentralizer.md) (module
[`ShiftCentralizerProof`](ShiftCentralizerProof.md)) and
`Langlands.Endoscopy.Weighted.Unramified.geometricExtension` of
[`GeometricExtensionStatement`](GeometricExtension.md) (module
[`GeometricExtensionProof`](GeometricExtensionProof.md)).
`semisimpleExtension_of` derives the target from these three statements
together with `denseDetection`, the proof of `DenseDetectionStatement`.
The three statements are used at the universes of `ClassData`: both
invariant spaces $C$ and $Y$ in the universe of $C$, the local field $F$
in its own universe and the extension field $K$ in the universe of $K$.

Fix $P$, class data $H$ and class shifts $U$. Write $m$ for the ambient
regular matching `P.h` and $\ell$ for the Levi matching `H.levi`, with
regular sets $V_m$ and $V_\ell$, and $T$ for the test transfer `P.T`.

## Two regular loci

`RestrictsRows` says that every $j\in V_m$ lies in $V_\ell$ and that the
two rows at $j$ coincide.

* `RestrictsRows.matchedInvariants`. A nonzero term $i$ of the ambient
  row at $j$ is a nonzero term of the Levi row at $j$. The matched
  invariant condition for $\ell$ gives $p(i)=d(q(j))$, which is the
  condition for $m$.
* `RestrictsRows.dense`. Since $V_m\subseteq V_\ell$, density of $V_m$
  gives density of $V_\ell$.

## Class transport

`classTransport_of_shiftTransport` proves `ClassTransportStatement` from
`ShiftTransportStatement` and `ShiftCentralizerStatement`. The topology on
the stable indices is the field `H.topIndex`, used as a local instance.

* **Row control.** `rowsNear_of_invariants`, applied to $m$, the matched
  invariants inherited from $\ell$ and continuity of $d$, gives
  `RowsNear` for $m$ between the ordinary filter at $d(c)$ and the
  stable filter at $c$.
* **Detection.** `detects_of_invariants`, applied with `denseDetection`,
  continuity of $q$ and of the stable evaluations and density of $V_m$,
  shows that $V_m$ detects the local stable test quotient at every $c$.
* **Geometric shifts.** `ShiftTransportStatement` is applied to the Levi
  matching $\ell$, the same transfer $T$ (`H.transfer` says that $T$ is a
  transfer for $\ell$), the density of $V_\ell$ from
  `RestrictsRows.dense`, the class maps and all the data of $U$: the
  translations, the class action $\sigma$, the locally constant
  character, the Levi row law `U.rows`, the group scheme, the Levi
  subgroup functor, the automorphisms and the weight and representative
  laws. `ShiftCentralizerStatement` is the second hypothesis of
  `ShiftTransportStatement`. Of its conclusion only the second component,
  `GeometricShifts` for $\ell$, is used. It mentions the matching only
  through $T$, so it is the `GeometricShifts` asserted for the class data.

The row law of the translations is only assumed on $\ell$. Commutation is
therefore derived on the Levi locus, while row control and detection are
derived on the ambient locus directly.

## Weighted identity

`ClassData.germSupports` takes `H.LocalExpansions` and the row control
and detection above. It builds the `GermSupports` with index type $C$,
source filters the ordinary class filters, stable filters the stable
class filters and the equisingular condition `H.equi`. The finiteness
fields and the local comparisons come from `H.LocalExpansions`.

`ClassShifts.deformations` builds the `Deformations` of these supports.
The two shifts are the transposes $x\mapsto (U.a\,x)^{*}$ and
$x\mapsto (U.b\,x)^{*}$ of the orbital translations. The root data,
weighted descent, covering and auxiliary shift data are those of $U$.
The general position field is `GeometricShifts.eventually`. For each
stable geometric $\delta$, it combines the commutation with $T^{*}$ and
the equisingular support of the shifted distribution on one neighborhood
of one.

`semisimpleIdentity_of_geometricExtension` assumes
`ClassTransportStatement` and `GeometricExtensionStatement`. At a member
$p_i$ of a family satisfying `RegularData.OnRegular`, it applies the third
component, `WeightedIdentityStatement`, to these supports and
deformations. The second conjunct is
`(p i).endoscopic δ = (p i).transferred δ` for every
$\delta\in$ `geometric (p i).B H.stableFilter`. By the definitions
`RegularData.endoscopic` and `RegularData.transferred` and
`Ordinary.transferred`, this is
$$
 \sum_{q'} i(q')\,s_{q'}(\delta)=r(T^{*}\delta),
$$
the equality of `SemisimpleIdentityStatement`.

## Relation to the source

The statement and its notation are described in
[`SemisimpleExtension`](SemisimpleExtension.md). The two inputs produced
by the class transport are those used by C. Mœglin and J.-L.
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), II.4.8 p. 309: for $a$ in general position near one, the
translate $\xi(a)\delta'$ is a combination of distributions satisfying
the hypotheses of II.4.5(3), and transfer commutes with translation. The
local comparisons on equisingular classes are those of II.4.5 p. 305,
and the expansions and the comparison of constant terms are those of
II.4.6–8 pp. 306–309 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
In this file they enter through the three statements above. The proof
uses no property of the class data beyond the fields of `ClassData` and
`ClassShifts` and the hypothesis `H.LocalExpansions`.
