# Standard components on the common pure tests

`Langlands.Endoscopy.Tempered.CriticalReadoutStatement` gives a conditional passage from a standard parameter with its determinant coordinates to `Signs.ArthurTerms` or `Signs.MokTerms` on the original simultaneous family. It assumes `CriticalComponentsStatement`, `ComponentSignsStatement` and `TorusEllipticStatement`. The relation with the global comparison is the evaluation of its two terms at a component, before summation.

Use the prescribed presentation $A$ of the sign data $B$ and regime $c$. The family $D$ has its given lifts on `Signs.X A c`. Fix global component terms $C$. A `Signs.StandardProducts A c D C` supplies a standard `ParameterImage` $\psi$, its determinant description, a homomorphism $\rho$ satisfying `ReadsDeterminants`, and a group isomorphism $e$ from $\psi$'s components to $C.S$. It also supplies a single section $l$ of `A.project` on the indicated range. For the index $i$ the global component is $e(\rho(l(i)))$, writing the additive group multiplicatively.

The input `D.PureTerms` gives **two separate product identities** at this index. There is one map `D.Test → C.H` independent of the component. For every test and index, the products use the same presentation with unchanged source. The operator side uses the distinguished factor, auxiliary factors, the infinite-place expression and the extra finite factors. The endoscopic side uses the corresponding matching targets, including the infinite product of stable factors. There is no assumed equality between the products. Constructing the parameter, its identification with global data, and the two product identities lies outside this implication.

The first conclusion preserves these formulas with the very same test map for every other section. For Arthur the regular case of `ArthurProducts` additionally asks for a barred model, finite scalar subgroup, the rotation torus of the doubled blocks and agreement of the elliptic set of $C$ with the geometric elliptic set. The conclusion `ArthurTerms` uses all the raw representatives, with the scalar kernel and the simultaneous inversion criterion in the regular case. There is no ellipticity constraint in an exceptional regime. For Mok, given `MokLabels` and `MokProducts`, the supplied labeling of $C.S$ followed by $e^{-1}$ reads the determinant of every raw vector. The conclusion `MokTerms` uses this labeling on all the representatives.

## Sources

The passage between the two presentations of a component is internal to `CriticalComponentsStatement`, `PureLocalizationStatement` and `CriticalSumStatement`. The products and ranges motivating these interfaces occur in the following passages.

* Arthur, *The Endoscopic Classification of Representations*, (4.2.4)–(4.2.5), (4.5.16) and §6.4, pp. 330–332, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, (5.1.12), (5.2.3)–(5.2.8), (5.7.23) and §7.4, pp. 201–204, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
