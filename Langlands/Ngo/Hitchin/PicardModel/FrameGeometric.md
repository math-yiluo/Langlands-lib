# Geometric connectedness of schemes of sections

`FrameWeil.geometric` treats restriction of scalars along a finite flat
morphism of locally finite presentation. If the original morphism is
smooth and affine with geometrically connected fibres, every smooth affine
model of its presheaf of sections has geometrically connected fibres.

Over an algebraically closed field the mark has the form
\(\operatorname{Spec}D\) for a finite projective algebra \(D\). Apply
the base change isomorphism for Weil restriction and the affine
representability isomorphism. Fully faithful Yoneda identifies the
pullback of the model with the affine restriction. Its connectedness
follows from `FrameWeil.affine_connected`. For an arbitrary field use
the surjective continuous map from the further pullback to its algebraic
closure.

`FrameWeil.torsor_geometric` uses the descent argument of
`Langlands.Ngo.Hitchin.RigidifiedComponentsProof`. After base change by
the torsor itself the action identifies the torsor with its group.
Geometric connectedness descends along this surjection.
