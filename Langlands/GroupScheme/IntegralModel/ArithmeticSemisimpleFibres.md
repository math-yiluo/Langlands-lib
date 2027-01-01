# Semisimplicity of the completed special fibres

`ReductiveModelData.eventually_semisimple` applies to an arithmetic model over the ring of \(S\)-integers with smooth structure map and connected reductive fibres over fields. If the generic group is semisimple, so are the special fibres of the completions outside finitely many places.

The proof specializes the open locus theorem `identityComponentSemisimpleLocusOpen`. At a field-valued point, `fieldIdentityComponentSemisimple_iff_mem_locus` tests semisimplicity of the identity component by membership in this locus. Connectedness identifies that component with the full pullback by `IdentityComponent.connectedIso`. At the fraction field point the model's generic isomorphism therefore gives membership. Take a basic open \(D(r)\) around this point contained in the locus. Then \(r\ne 0\), and every field pullback in which \(r\) remains nonzero is semisimple.

The diagonal adele of \(1/r\) is integral at almost all finite places. Outside \(S\) at such places it supplies an inverse to the image of \(r\) in the completed valuation ring. Thus the map to the residue field sends \(r\) to a nonzero element. The base change composition isomorphism and `specialFibreAlgebraBaseIso` identify this field pullback with the special fibre of the completed model.
