# The residual packet at a proper tempered Levi

`CalibratedResidualStatement` is a conditional application of the connected generic member argument of AGIKMS, Corollary D.1.3 and the setup of D.2, pp. 180–182. It addresses the residual group of a table presentation with at least one general linear block. The field for the connected charts is a finite extension of a \(p\)-adic field.

Let \(x\) be the ambient key and \(y_0\) the residual key. Assume the ambient parameter is presented and tempered. The character relations used are ECR1 at tempered keys of strictly smaller standard degree than \(x\), and ECR2 in that range on the group of \(y_0\). The general linear duality preserves dimensions. For every residual sign the ordered cuts satisfy `OrderedResidual.Geometry`, and the ordered image and lifting statements are hypotheses.

The connected packets belong to a `TablePackets` family containing \(y_0\). At the prescribed Whittaker datum the source chart has an occurrence bijection preserving full labels and the pairing on the connected image. Assume principal calibration there. For each connected sign nonzero in the full component quotient, both factor keys must lie in the family, with principal calibration for all their Whittaker data. Assume split calibration for the indicated charts and all realizing coordinates of each product. These are analytic inputs. In the even orthogonal case the chart involution must preserve the Whittaker datum up to conjugation. The subgroup and character on the table group are identified with the chart datum through its map to the identity component.

The conclusions are simultaneous.

* On every ordered cut one obtains `ProductECR` for the original full packet and `OrderedResidual.Result` for the same orbital data.
* The character subgroup lies in the identity component. `ResidualSelection` gives a connected selection meeting every full restriction, carrying the connected signs and having a unique generic member with trivial connected pairing.
* For every irreducible embedding into any full restriction the space of forms for this datum is zero or one-dimensional. This includes constituents outside the selection.

The split factors are needed for the connected pairing only at nonzero quotient classes. This is the range in which both degrees drop strictly from the residual degree. The assertion does not identify a full label outside the connected image or normalize the action of an outer element.
