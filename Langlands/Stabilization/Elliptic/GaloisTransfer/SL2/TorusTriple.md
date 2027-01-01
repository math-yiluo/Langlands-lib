# The endoscopic torus triples of SL₂

Let $F$ be a number field, $G=\mathrm{SL}_2$ over $F$ (`group F`), $M$ a dual model of
$G$ for a matrix L-group $L$, `I : TraceIndex p` a trace parametrization for a presentation
`p` of the quadratic extensions of $F$, and $e$ a bijection of the elliptic traces with the
strongly regular elliptic strong classes of $G$ such that `(e t).geometric = I.cl t`. For a
quadratic extension $E$ with presentation $F(\sqrt d)$, the elliptic endoscopic group of
$G$ attached to $E$ is the torus $E^1$ of norm-one elements (Labesse and Langlands,
*L-indistinguishability for SL(2)*, Canad. J. Math. 31 (1979); Kottwitz, *Stable trace
formula: elliptic singular terms*, Math. Ann. 275 (1986), §9). The module
`Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TorusTriple` constructs, for every
such $E$, a general elliptic triple (`GaloisEllipticTriple F L`) carrying the structure
`TorusTransfer I e M B E` of [`Transfer`](Transfer.md), on every triple $B$ equivalent
to it:

* `TorusTriple.torusTransfer_exists hS hT hC hX I e he M E` gives an elliptic triple $A$
  such that every $B$ with `A.Equivalent B` carries a `TorusTransfer I e M B E`;
* `torusTriples hT hC hX : TorusTriplesStatement` (the statement of
  [`TransferReduction`](TransferReduction.md)) is this for all data, with `SL2.strongIndex` from
  [`StrongIndexProof`](../../SL2/StrongIndexProof.md) in place of `hS`;
* `transfer_of_existence hT hC hK hX : TransferStatement` combines it with `transfer_of` of
  [`TransferReduction`](TransferReduction.md). Its conclusion is
  `Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.TransferStatement`.

The results assumed are passed as hypotheses. They are the statements for general
elliptic triples in the namespace `Langlands.Stabilization.Elliptic.GaloisTransfer`,
together with one statement for $\mathrm{SL}_2$:

* `SL2.StrongIndexStatement` (`hS`, [`StrongIndex`](../../SL2/StrongIndex.md));
* `GaloisTransfer.RegularTransferStatement` (`hT`, [`RegularTransfer`](../RegularTransfer.md));
* `GaloisTransfer.EndoscopicPairCorrespondenceStatement` (`hC`,
  [`EndoscopicPairCorrespondence`](../EndoscopicPairCorrespondence.md));
* `GaloisTransfer.EndoscopicPairExistenceStatement` (`hX`, Kottwitz (1986), Lemma 9.7 in
  the strongly regular case, [`EndoscopicPairExistence`](../EndoscopicPairExistence.md));
* for `transfer_of_existence`, `GaloisTransfer.RegularCoefficientStatement` (`hK`,
  [`RegularCoefficient`](../RegularCoefficient.md)).

This file does not prove them. The axioms used are `propext`, `Classical.choice` and
`Quot.sound`.

## Dual roots of an endoscopic group

* `isDualRoot_conj`: an admissible element `y` for choices `b` of `A.H` and `a` of `G`,
  with `y * A.sDual * y⁻¹ = M.embed a u₀`, carries a dual root of `A.H` to a dual root of
  `G` along the torus isomorphism; since the root subgroup commutes with $s$, the point
  `u₀` takes the value `1` on the image root.
* `value_ne_one_of_coroot`: for a choice `a` of $G$ whose torus is a norm-one torus, with
  `IsIso a.scToTorus`, a nontrivial element of the Kottwitz group is not trivial on any
  coroot. The coroot generates the cocharacters of the simply connected torus.
* `not_isDualRoot`: hence, if `toScDual a u₀` is a nontrivial element `κ` of the Kottwitz
  group, the dual embedding `A.model.embed b` has no dual roots.
* `isIso_inclusion_of_not_isDualRoot`: a maximal torus of the quasi-split group `A.H`
  whose dual embedding has no dual roots is the whole group. Over the algebraic closure it
  is a split maximal torus without roots (`isIso_of_roots_eq_empty`), and isomorphisms
  descend along `F → K` (`isIso_of_baseChange`, with `fieldExtension_fpqc`).

## Representatives

* `mem_dual_of_mem`: the dual group of the L-group `A.galoisL` of the triple lies in
  `L.dual`. It equals the dual group of the extension datum (`A.dual_eq`), which lies in
  `L.dual` (`A.D.le`).
* `map_baseChange_point`: a rational torus isomorphism matching two rational points
  matches their base changes to the algebraic closure.
* `hasStrongImage_of_stable_eq`: `HasStrongImage M B r` depends only on the stable class of
  `r`. Two representatives of one stable class are related by `strongRepresentativeDescent`,
  and `B.model.compare` turns the conjugation into a dual element.
* `exists_comesFrom_of_transfer`: an admissible transfer between arbitrary representatives
  of an endoscopic class `w` and of a strong class `c`, matching the rational points, gives
  `∃ κ, ComesFrom M B w ⟨c, κ⟩`. Both representatives are descended to the chosen ones and
  the dual embeddings compared; `κ` comes from `exists_embed_conj_s`,
  `embed_galois_conj_s`, `toScDual_mem_fixedDual` and `mem_kottwitzGroup`.

## Ellipticity and commutative groups

* `isEllipticTorus_of_isIso`: ellipticity passes along an isomorphism of the preimage tori
  over $F$; `isEllipticTorus_transport`: hence it holds for `TransferCoefficient.transport
  a e`, whose preimage torus is that of `a`.
* `isRepresentedBy_id_of_comm` and `centralizer_of_isIso`: in a commutative group scheme
  the centralizer of every section is the whole group, so a choice whose torus inclusion is
  an isomorphism represents the centralizer of each of its rational points.
* `groupIsoOf ψ`: the isomorphism of group schemes underlying an isomorphism of commutative
  group schemes; `map_comp_apply`, `map_inv_map_hom`: rational points along composites and
  isomorphisms.
* `extendSection_injective` and `eq_of_classes_eq`: in a group isomorphic to a commutative
  group scheme, the geometric class of a rational point determines the point.
* `isEmpty_iso_comm T`: `group F` is not isomorphic to `T.toGrp` for a commutative group
  scheme `T`, since two unipotent rational matrices of $\mathrm{SL}_2(F)$ do not commute.
* `trace_sq_eq_four`: an element `δ` of $\mathrm{SL}_2(R)$ with `δ ^ 2 = 1` has
  `δ.val.trace ^ 2 = 4`;
  `sq_eq_one_of_im_eq_zero`: a norm-one element with vanishing imaginary part squares to
  one.

## Torus data

`torusRep d z` is the strong representative of $G$ given by a regular rational norm-one
point `z` on the torus of the model `torusModel d`; `torusRep_stable` identifies its stable
class with `geometric z.val`.

`TorusData M B d` consists of a choice `b` of `B.H` with `IsEllipticTorus b` and
`IsIso b.inclusion`, an isomorphism `torusIso : b.torus ≅ schemeTorus d`, and a dual
element `x` with `AdmissibleVia M B b (torusModel d).choice ((TC).mapIso torusIso) x`.
From such data:

* `TorusData.groupIso`: the isomorphism `(schemeTorus d).toGrp ≅ B.H`;
* `TorusData.rep z`: the strong representative of `B.H` at the norm-one point `z`, with
  `hasStrongImage`; `TorusData.cls z` its endoscopic class, for regular `z`;
* `TorusData.cls_geometric`: the geometric class of `D.cls z` is `classVia D.groupIso` of
  the point; `TorusData.cls_injective` follows from `eq_of_classes_eq`;
* `TorusData.exists_comesFrom`: `D.cls z` comes from a pair over every strong class with
  the geometric class of `z`, by `exists_comesFrom_of_transfer` with `torusRep d z`;
* `TorusData.not_comesFrom_one`: no class of `B` comes from a pair `⟨c, 1⟩` over a class
  with an elliptic trace. By `comesFrom_neutralClass` that pair also comes from a class of
  the principal triple, so `hC` would give an isomorphism `group F ≅ B.H`, and `B.H` is
  isomorphic to the norm-one torus, contradicting `isEmpty_iso_comm`;
* `TorusData.pair`: `ComesFrom M B (D.cls z) q ↔ q.1 = e (I.tr ⟨E, z⟩) ∧ q.2 ≠ 1`, from
  the two previous items, the uniqueness in `hT`, and the Kottwitz group of order two
  given by `hS`;
* `TorusData.cls_surjective`: every endoscopic class of `B` is some `D.cls z`. The point of
  its representative is regular: otherwise it squares to one, and so does the rational
  matrix of the strong class from which the class comes by `hT`. By `I.rational` the trace
  `t` of that matrix is the elliptic trace of the class, so `t ^ 2 - 4` is not a square,
  while `trace_sq_eq_four` gives `t ^ 2 = 4`;
* `TorusData.transfer`: the resulting `TorusTransfer I e M B E` for `d = (p E).d`.

## Equivalent triples and existence

* `TorusData.transport D e x₁ h`: from `h : A.Realizes B e x₁`, torus data on `A` give
  torus data on `B`. The new choice is `TransferCoefficient.transport D.b e` with the same
  torus isomorphism. `A.Realizes B e x₁` provides a choice `c` of `B.H`, an isomorphism
  `f` of tori with `D.b.inclusion ≫ e.hom = groupHom f.hom ≫ c.inclusion`, and `y` in the
  dual group `B.D.dual` of the extension datum of `B`, conjugating the dual embedding of
  `A` to that of `B` at `c`. `B.model.compare` (with `innerIso_one_hom`) gives `w` in
  `B.galoisL.dual` relating the embeddings of `B` at `c` and at the transported choice.
  `mem_dual_of_mem` and `B.D.le` put `w` and `y` in `L.dual`. The new dual element is
  `D.x * (w * y * x₁)⁻¹`.
* `exists_torusData hS hX I e he M E`: some triple carries `TorusData M A (p E).d`. Take a
  regular point `z` (`TransferCoefficient.nonempty_regularPoints`), the strong class
  `c = e (I.tr ⟨E, z⟩)` and `κ ≠ 1` in its Kottwitz group (`exists_kottwitz_ne_one`).
  `hX` gives a triple `A` and a class `w` with `ComesFrom M A w ⟨c, κ⟩`. By
  `not_isDualRoot` (with the norm-one torus and `IsIso c.rep.a.scToTorus` given by `hS`)
  and `isIso_inclusion_of_not_isDualRoot`, the torus inclusion of the representative of
  `w` is an isomorphism. Descending `c.rep` to `torusRep (p E).d z`
  (`strongRepresentativeDescent`, `M.compare`) gives the torus isomorphism and the dual
  element.
* `torusTransfer_exists`: `exists_torusData`, then `TorusData.transport` to each equivalent
  triple and `TorusData.transfer` there.
