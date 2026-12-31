# Transitions on an affine overlap

Let $V,V'$ be two refinements, with corrected transitions $r,r'$, and let their product over the ambient space cover an affine overlap faithfully flatly. Assume this product is affine as well. `Problem.bridge` constructs a mixed transition $x(u,v)$ taking a frame on the second refinement to one on the first.

Pull the two corrected transitions to the product. The preliminary transition evaluated on its projections intertwines these pullbacks after applying the homomorphism and modulo the ideal. Both verifications use two applications of the corresponding preliminary cocycle law. `Cover.compare` therefore gives $x$ with the two prescribed values and the exact identity
$$
x(u,w)r'(w,z)=r(u,v)x(v,z).
$$
Taking $z=w$ or $u=v$ gives the two mixed cocycle identities, since a cocycle is the identity on diagonal pairs.
