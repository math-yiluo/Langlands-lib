# Field automorphisms acting on framed Harris sublevel lifts

Over an algebraically closed field, the fundamental group at the identity
point is trivial. `cmFieldFramedSublevelLift` therefore assigns each frame
of a pulled-back coarse representative its finer-level orbit over the field.

Let a field automorphism over the reflex field fix the map to the coarse
base. `cmFrameTransportAtFixedPoint_identity` identifies the transported
coarse frame with left monodromy by `pointPrecompositionAut`. The proof
pushes the path induced by the field automorphism to the coarse base
and uses its action on finite étale fibres by precomposition.

`representedCMFramedSublevelMap_precomp_fieldAutomorphism` computes
precomposition of the finer-level point using this frame action. The
fixed-point comparison for represented finer lifts applies because the
fundamental groups at the identity field point and its composite with
the automorphism are both trivial. The latter follows from conjugation
along the point-isomorphism path.
