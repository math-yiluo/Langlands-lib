# Uniqueness of the trace at a test function

`Langlands.RealReductive.HasTraceUniqueStatement` is S2.6 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md).
For a Hilbert representation of a linear real reductive group, fix a subgroup
`H`, its measure `μ` and a test function `f`. If `HasTraceOn` holds for two
values, those values agree. This includes both the top subgroup used for
ordinary characters and the compact-centre subgroup used for slice traces.
The uniqueness is elementary. Each integrated operator takes every vector
to the same Bochner integral, so extensionality gives equality of the
operators and hence of their traces.

## Source

A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), §X.1,
printed pp. 333–334, gives the integrated operator and trace description
for ordinary character values. Source ID
`knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
