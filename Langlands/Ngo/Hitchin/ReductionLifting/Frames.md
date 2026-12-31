# Relative torsor frames

For a left torsor $P$ on $W$, write $p$ for a section over $a:U\to W$. The predicate `Cover.Frames` says that $g(u,v)$ takes $p(v)$ to $p(u)$ for points over the same base point. Simple transitivity on the double intersection gives such a transition, and freeness on triples gives the cocycle law.

`Cover.realize` is the converse for an fppf cover and a smooth affine group. It converts the transition to a `GroupScheme.Cocycle` over the underlying scheme of $W$. The multiplicative equivalence on points of a base change transports the cocycle law and its naturality. `CocycleFppfDescent.exists_torsor` then gives a torsor with frame. The formula `Excision.act_left` translates the resulting frame identity back to the original base.
