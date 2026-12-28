# Inertia on Lie coordinates of a geometric grading

For a geometric grading $Γ$, `GeometricGrading.periodIndex` packages the period $m$ as a tame index. The field element $m$ is nonzero by `Γ.unit`. By `TransportGeneration.exists_generator`, one can choose a compatible system of roots whose component at $m$ is primitive. Taking a power and inverting gives a system with component $ζ^{-1}$, where $ζ$ is the root specified by $Γ$.

`GeometricGrading.autLie_pow_expand` assumes all root values at $v$ have denominator prime to the characteristic. If the component of $ξ$ at $m$ equals $(ζ^c)^{-1}$, the differential of $θ^c$ acts in the split coordinates by `t.act v ⟨1, ξ⟩`.

## Proof

Let $f$ be the Lie action of $θ$. The iteration rule `SplitChart.autLie_pow` gives $f^m=1$. Thus $f$ is annihilated by the separable polynomial $X^m-1$ and is semisimple. The split coordinate expansion gives finite dimension, so the eigenspaces span over the algebraic closure.

For a nonzero eigenvector, applying $f^m$ shows its eigenvalue is an $m$-th root of unity. Write it as $ζ^n$. In `mem_geometricGrade_of_eigen` we transport the eigenvector equation across the kernel base change equivalence. The theorem `rootsGrade` translates it to membership in the cyclic grade indexed by $n$. The grading axiom `Γ.grade` then puts the tuple $y$ of coordinates in `t.geometricGrade v d` for $d=n/m$.

The denominator of $d$ divides $m$. By `Transport.mem_geometricGrade_iff_smul_act`, the transform of $y$ by the given inertia element, scaled by its multiplier at $d$, equals $y$. That multiplier is $(ζ^c)^{-n}$ by `multiplier_of_mul_eq`. Hence the transform is $(ζ^n)^c y$, which is the action of $f^c$. The equalizer of these two linear maps therefore contains every eigenspace, proving the formula on the whole Lie algebra.
