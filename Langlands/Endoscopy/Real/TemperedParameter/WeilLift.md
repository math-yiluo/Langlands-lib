# Homomorphisms out of the real Weil group from their restriction to ℂˣ

`Langlands.Endoscopy.Real.TemperedParameter.WeilLift` collects elementary facts about the real Weil group $W_{\mathbb R} = \mathbb C^\times \sqcup \mathbb C^\times j$ (the Library's `RealWeil`, with $j^2=-1$ and $j z j^{-1} = \bar z$) that reduce the construction and the analytic properties of a homomorphism $W_{\mathbb R}\to G$ to its restriction to $\mathbb C^\times$ and the image of $j$. They are elementary consequences of this presentation of $W_{\mathbb R}$, proved here directly.

## Normal forms

`eq_ofComplex` and `eq_ofComplex_mul_j` write an element `w` of parity `false` as `ofComplex w.complexPart`, and one of parity `true` as `ofComplex w.complexPart * j`. `j_pow_four` proves $j^4=1$ from $j^2 = -1$.

## The lift

For a group `G`, a homomorphism `ρ : ComplexWeil →* G` and `J : G` with
$J\rho(z)J^{-1} = \rho(\bar z)$ (`hconj`) and $J^2 = \rho(-1)$ (`hsq`), `weilLift ρ J hconj hsq` is the homomorphism $z j^b \mapsto \rho(z) J^b$. Multiplicativity is checked on the four parity cases with the two relations. `weilLift_ofComplex` and `weilLift_j` evaluate it on $\mathbb C^\times$ and at $j$.

## Properties determined on ℂˣ

For `f : RealWeil →* ComplexGL N`:

- `semisimpleOnWeil_of_complex`: if every $f(z)$, $z\in\mathbb C^\times$, is semisimple, then `f` is `Parameter.SemisimpleOnWeil`. For $w = zj$ choose $u$ with $u^2 = z$ and put $a = u\bar u$ and $X = u j u^{-1}$. Then $w = aX$, $a$ is real so it commutes with $j$ and hence with $X$, and $X^4=1$. So $f(w)$ is the product of the commuting semisimple matrices $f(a)$ and $f(X)$ (the latter of finite order, `isSemisimple_of_pow_eq_one`), and is semisimple by `Module.End.IsSemisimple.mul_of_commute`.
- `boundedOnWeil_of_complex`: if $f(\mathbb C^\times)$ has compact closure $K$, the image of `f` lies in the compact set $K\cup K f(j)$, so `f` is `Parameter.BoundedOnWeil`.
- `continuous_of_complex` (for any topological group target): if $z\mapsto f(z)$ is continuous then `f` is continuous, since on the clopen set of parity `true` it is $w\mapsto f(\mathrm{complexPart}(w))\,f(j)$ and on its complement $w\mapsto f(\mathrm{complexPart}(w))$.
