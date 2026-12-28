# Residual and global inputs to the projected comparison

`CriticalProjectionStatement` supplies three hypotheses of
`ProjectedData.mk` from a single local system. Assume the component
conclusions strictly below $H$ and the restricted comparison at $H$.
Fix a matched row at a site of $H$, a proper Levi of the site's group
and a predicate on the allowed lengths of matching sums.

* For every tempered residual key of strictly smaller degree, the
  second endoscopic character relation holds in the same table.
* For each such key, every representative and every allowed length
  other than one, `ECR.Parabolic.TensorRelation` holds with the packet
  and ordered transfer of that key. This includes the empty sum if
  length zero is allowed.
* For the row's assembled parameter with its finite and spectral tests,
  the global comparison is in the principal or companion range. Each
  range permits the Arthur or Mok case. In particular the companion
  alternative is retained for the singleton symplectic double.

The additional hypothesis `TablePlace.ResidualCharts` applies only if
some length other than one is allowed. For each of the indicated keys
and representatives it asks for ordered cuts with `KernelRows` and
`OrderedResidual.Geometry`, and a `ReferenceChart` with `Generated`.
These conditions provide control of the kernel of the ordered orbital
vectors and generation by overlapping matching pairs. They remain
geometric inputs. The character relations used with them are all at
strictly smaller degree.

The projected application separately requires local operator and
packet models, transfer, normalization, a connected lift and tests.
The assertion here stops before scalar removal. Its formulation is the
specialization of `KernelRows.tensorRelation` and `CriticalRow.Restricted`
to those three arguments of `ProjectedData.mk`. For the residual slot
and connected application see Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Lemma 6.3.1(1), pp. 106–107 and
Theorem D.2.1 and Remark D.2.2, pp. 181–182. The critical ranges come
from Arthur, *The Endoscopic Classification of Representations* (2013),
§6.4, pp. 330–332 and Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5,
§7.4, pp. 201–204.
