# The frame on the reduction

For a smooth affine group, the torsor projection is smooth by descent along the torsor itself, using the shear isomorphism and affineness of the torsor. Apply `Param.cover` to this projection on the closed fibre. `ReducedFrame` records the resulting frame as a point over every test on the chart where the parameter ideal vanishes. Each such point factors through the reduced chart by the two pullback squares. Monicity of the closed immersions gives naturality.

For a map from the reduced torsor to a smooth affine group torsor on the ambient family, lift the image of the frame from the closed subscheme of the affine chart by `Param.lift`. The factorization property of `Param.inc` shows this lift has the prescribed image on every test where the parameter ideal vanishes.
