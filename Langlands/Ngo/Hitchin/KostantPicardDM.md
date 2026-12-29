# Picard stacks at anisotropic cameral parameters

`KostantPicardDMStatement` states a geometric-fibre criterion derived from
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.5.5
and §§4.5.6–4.5.7 (pp. 62–63), §4.10.5 and §§4.11.3–4.11.4 (pp. 73–75).
The fixed torus bound used there for automorphisms motivates the section
bound here. This statement concerns the Picard stack. It does not assert
the Deligne–Mumford property of the Hitchin stack in §4.11.4, or the
centre and Lie algebra identities of Proposition 4.5.5.

Take a smooth proper geometrically connected curve over a field in good
characteristic for the pinned datum. Use compatible outer actions, a
finite outer group of invertible order, a representing finite étale cover
for the outer torsor, and a Kostant pair with centralizer data. For the
line bundle $D$ the coefficient group is `C.lineGroup D`, including the
outer twist. At a parameter $a$ over an algebraically closed extension,
let $J_a$ be its pullback to the geometric curve.

Use the subgroup pair `L` of the normalized split cameral cover with a
specified lift over the regular locus. Assume that the stabilizer `L.2`
of its component fixes no nonzero cocharacter in the Weyl and outer
action. This is the lattice condition associated with anisotropy. It
permits a finite étale fixed torus bound without a degree hypothesis on
$D$. The two conclusions are as follows.

* The group functor of sections of $J_a$ on families embeds naturally
  in the points of a finite étale commutative group.
* Assuming `UnframedPicardPremise`, the groupoid stack of $J_a$-torsors
  `parameterStack` is Deligne–Mumford. The premise asks for a smooth group
  representing the fppf sheaf of unframed classes for groups with this
  section bound. The conclusion concerns the stack retaining all arrows.

This file states the criterion for one geometric parameter at a time.
