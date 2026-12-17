# The Picard action from a family of centralizer maps

This is the local twisting construction in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.3, pp. 41–42, in the generality of a
comparison on one invariant fibre. The geometric input from §2.1 is
expressed on points over every test scheme. For an invariant map $χ$
and reference section $γ$, a `CentralizerFamily` consists of homomorphisms
from a group $J$ on the disc to the stabilizers of points $z$ with
$χ(z)=χ(γ)$. They must commute with change of test scheme and transform
by conjugation under the structure group $G$. No regularity is required
of the special value of $γ$.

* The invariant of any Springer section agrees with that of $γ$ on the
  frame. Invariance extends this equality to every point of the torsor
  over the puncture by simple transitivity. Flatness of the torsor and
  separatedness of the invariant target extend it over the disc.
* Evaluation at $γ$ gives a homomorphism `hom` of group schemes by
  Yoneda. It fixes $γ$. Evaluation at the section in the coordinates of
  a torsor point $p$ gives `operator`, a homomorphism $φ_p$ on test points.
* The formula $j⋅p=φ_p(j)^{-1}⋅p$ commutes with the torsor action by
  conjugation equivariance. Commutation and the homomorphism law imply
  the action law. Naturality makes the formula a scheme action, obtained
  on the product by evaluating at the projections. The frame condition
  follows from specialization to $γ$. This gives `integralAction` and
  proves the extension property.
* `action` uses the existence theorem for twisted torsors and the action
  laws on stable loci. It assumes affine $G$, commutative flat affine
  $J$ locally of finite presentation and separated targets for the section
  and invariant. Taking the full image condition gives the Springer fibre,
  and taking the regular open gives its regular part. `restrict` allows
  precomposition with a homomorphism of integral group models.
