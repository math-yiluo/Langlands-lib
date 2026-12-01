# Scalar extension of compatible closed forms

Pull the affine cover back along the projection from the actual base change.
On each tuple intersection the section ring is the tensor product of the old
section ring with the new base. Base change of Kähler differentials identifies
the pulled-back frame with the scalar extension of the old chart basis. The
semilinear pullback commutes with restrictions and the exterior derivative, so
its forms are compatible and closed. `ClosedFormBasis.scalarExtension` records
the resulting frame.

If the structure maps on global functions are isomorphisms over both bases,
the frame gives bases of the old and new modules of compatible closed forms.
`closedFormsScalarEquiv` then identifies scalar extension of the old module with
the new one. Its linear map is `scalarClosedFormsMap`, the tensor extension of
the actual semilinear pullback. This gives the closed-form comparison for the
left term of the degree-one Hodge sequence considered by Lan, *Arithmetic
compactifications of PEL-type Shimura varieties*, 14 March 2021 revision,
§2.1.6.
