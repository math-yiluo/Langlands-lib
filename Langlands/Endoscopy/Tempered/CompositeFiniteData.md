# Composite twisted GL data over a nonarchimedean field

The module `Langlands.Endoscopy.Tempered.CompositeFiniteData` builds the
`CompositeData B yp ym` of `CompositeCycleMatchStatement` for a composite elliptic
twisted endoscopic datum of `(GL(n,E), θ)` over a nonarchimedean local field.
This is the situation of [Arthur, Lemma 6.6.3, pp. 357–358] and
[Mok, Proposition 7.7.1]. The module contains definitions and lemmas about
them only. It states no character identity.

## Setting

The structure `Local B Dt yp ym` collects the local data. Its fields fix the
following conventions.

* **Fields and twist.** `F` is a nonarchimedean local field of characteristic
  zero (`IsNonarchimedeanLocalField`, `CharZero`). `E` is a nonarchimedean local
  field with a continuous `F`-algebra structure. `σ` is a continuous
  `F`-automorphism of `E` with `σ² = 1` whose fixed points lie in `F`. If `σ = 1`
  then `[E:F] = 1`, so `E = F`. If `σ ≠ 1` then `[E:F] = 2`, so `E/F` is
  quadratic with Galois automorphism `σ`. `field_eq` ties this to the packet
  table: the table has no quadratic datum (`K = none`) exactly when `E = F`.
  This is Arthur's series, and the other case is Mok's. The twist is
  `Local.theta = glTwist σ n`, the Library twist of `Langlands.Endoscopy.glTwist`
  with `n = n₊ + n₋`.
* **Composite datum.** `yp`, `ym` are keys of the packet table `B`, with groups
  `G₊ = yp.G` and `G₋ = ym.G` of standard degrees `n₊`, `n₋`. `Composite`
  lists the allowed pairs of an elliptic composite datum [Arthur, §1.2,
  pp. 11–12; Mok, §2.4, p. 19]. For `E = F` one factor is `SO(2a+1)` with
  `a > 0`. The other is `Sp(2b)`, or an even orthogonal group with `b > 0`.
  For quadratic `E` both are unitary groups of positive rank. Either factor
  may come first. `Composite.degree_pos` shows `0 < n₊` and `0 < n₋`, so
  `n₊, n₋ < n`.
* **Discrete parameters.** `DiscreteKey B y` requires that the parameter of
  the key is tempered, that its packet entry has no paired part (`bad = 0`), and
  that its blocks are distinct. These are the discrete parameters `φ₊`, `φ₋`
  of `G₊`, `G₋`.
* **Transfer.** `pinned : Real.PinnedTransfer (glTwist σ n)` is the pinned
  twisted transfer of `Langlands.Endoscopy.Real.FiniteLocalComparison`. It
  consists of a standard module with a pinned Whittaker functional, an
  intertwiner `twist.op` for `θ` that fixes the functional (AGIKMS §1.4, p. 18),
  a surjective equivariant projection onto `π`, and the descended operator `op`.
  It also has a Haar measure `μ` on `GL(n,E)` and a space `X` of matching pairs.
  The two components of a pair are a test on `GL(n,E)`, through `realize`, and
  a test on the endoscopic side, through `right`. Their orbital rows agree
  (`rows`). The rows carry the measure and transfer-factor conventions. The
  measures are `μ` on `GL(n,E)` and compatible measures on centralizers. The
  transfer factor is the Whittaker-normalized factor `Δ_A` of AGIKMS §F.7,
  p. 212, as described in `Real.FiniteLocalComparison`. Lean does not check that
  the supplied orbital families and measures are these. Supplying them correctly
  is part of supplying `Local`.
* **Stable packet distributions.** `targetFunction` presents endoscopic tests as
  functions on `G₊ × G₋` (`B.S.Point`). `packetValue` pins the stable form of
  the transfer. Take a test whose function is a finite sum of tensors
  `∑ hp j ⊗ hm j` of connected tests. On such a test the stable form takes the
  value `∑ S_{φ₊}(hp j) S_{φ₋}(hm j)`. Here `S_{φ±}` is the stable packet
  distribution `B.S.connectedValue (B.P y) (B.packet y)` of the key. This is
  the product `S^{G₊}_{φ₊} ⊗ S^{G₋}_{φ₋}` [Arthur, §2.2, pp. 64–65].
* **The representation attached to `φ`.** `chart j` identifies `GL(n_j, E)`
  with the GL group of the transfer datum `Dt.gl` of the key, compatibly with
  the twists (`chart_twist`). `Dt.gl (keys yp ym j)` carries the representation
  of `GL(n_j,E)` attached to `φ_j`. `shape` is the block shape `(n₊, n₋)`.
  `leviHalfModulus` is `δ_P^{1/2}` for the upper block parabolic `P`. It is
  computed from the Levi action on the Haar measure of the unipotent radical
  (`HaarModulus.halfCharacter`) and pulled back to the block Levi. The field
  `normalizing` is a smooth character equal to it. `attached` is an
  equivalence of `π` with the normalized parabolic induction
  `shape.productInducedOf normalizing` of the two factor representations. So
  `π` is the representation of `GL(n,E)` attached to `φ = φ₊ ⊞ φ₋`. It is
  generic because it is a quotient of the standard module with a nonzero
  Whittaker functional. `irreducible` records its irreducibility, which holds for
  induction from tempered representations of GL.

## The composite datum

`Local.toCompositeData` is the `CompositeData B yp ym` with these components.

* `glGroup = Local.group`. This is `glGroup E n μ`: `GL(n,E)` with its Borel
  σ-algebra, the Haar measure `μ` of the pinned transfer, and the whole group
  as identity component. `toCompositeData_haar` records the measure.
* `rep = Local.rep` is the isomorphism class of `π`, as an admissible
  irreducible class. `Local.modelEquiv` is a chosen equivalence between the
  model of the class and `π`.
* `extension = Local.extension` is the descended Whittaker-normalized operator
  `op`, transported to the model. `extension_intertwines` shows that it
  intertwines the model with its composite with `θ`. `extension_descends` shows
  that in the coordinates of the standard module it is the descent of the
  Whittaker-normalized operator `twist.op`. `op_whittaker` shows that `op`
  fixes every linear form on `π` whose pull-back to the standard module is a
  multiple of the pinned Whittaker functional.
* `twist = θ` (`toCompositeData_twist`). The embedding type is `PUnit`, since
  the L-embedding is fixed by the keys and the transfer.
* `matching _ f h` holds when some matching pair `x` of the pinned transfer has
  `realize (left x) = f` and `targetFunction (right x) = h`. So `f` matches a
  sum of tensors when both are the two components of one matching test.

`extendedTheta_eq` identifies the twisted character of the datum,
`Θ̃_φ(f) = tr(π(f) ∘ op)`. It is `BaseChange.twistedDistribution` of `π` with
`op` for the measure `μ`. `Local.forms` is the pinned form pair
`PinnedTransfer.forms`. Its twisted form is this trace on `realize (left x)`.
Its stable form is the stable value on `right x`. `exists_forms_of_matches`
combines the two pinnings. For every matching `f` and tensor sum it gives one
test `x` of `Local.forms`. At `x` the twisted form equals `Θ̃_φ(f)`, and the
stable form equals `CompositeData.value`, the value of
`S^{G₊}_{φ₊} ⊗ S^{G₋}_{φ₋}` on the tensor sum.

## Scope

The structure takes the transfer, the packet distributions, the factor
representations and their identification with `π` as data. It does not
construct them from `φ₊` and `φ₋`, and Lean does not compare them with the
sources. Only `field_eq` relates the packet table to `E`. Any further
compatibility between `B`, `Dt` and the local fields is part of the data.

## References

* [Arthur] J. Arthur, *The endoscopic classification of representations:
  orthogonal and symplectic groups*, AMS Colloquium Publications 61, 2013,
  §1.2 pp. 11–12, §2.2 pp. 64–65, Lemma 6.6.3 pp. 357–358.
* [Mok] C. P. Mok, *Endoscopic classification of representations of
  quasi-split unitary groups*, arXiv:1206.0882v5 (2013), published in
  Mem. Amer. Math. Soc. 235 (2015), no. 1108; page numbers are those of
  arXiv version 5: §2.4 p. 19, Proposition 7.7.1 p. 214.
* [AGIKMS] H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and
  S. W. Shin, *Local intertwining relations and co-tempered A-packets of
  classical groups*, arXiv:2410.13504v3, §1.4 p. 18 and §F.7 p. 212.
