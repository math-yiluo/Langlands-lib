# Common covers for evaluation of the generic normal Harris coefficient

`cmHarrisNormalLefschetzFrameCover` is the étale scheme over a chosen CM level
given by a finer level. It covers the base by `cmSchemeTower_map_surjective`.
`cmHarrisNormalLefschetzFrameLevel` intersects the transport levels of the two legs
with a third compact open level, so the same chart can carry additional level
structure.

A lift to a level below both transport levels induces `cmHarrisNormalLefschetzFrame`.
Both maps to the intermediate coefficient cover forget to the same level, by
`smallCMInclusion_trans`. The first coordinate of each source lift is expressed by
`cmHarrisTransportFrameLift_toSource_fst`. Its proof uses
`cmNormalTransportToSource_fst` and the fact that restricting a transporter
preserves its translating element.
