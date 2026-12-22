# Twisted fixed points along a central series with rational layers

`Langlands.CentralSeriesCoordinates H V` packages a descending series of subgroups
`step j` of a group \(H\) that is trivial from the step `length` on and satisfies
\([H, H_j] \subseteq H_{j+1}\), written as `x * y * x⁻¹ * y⁻¹ ∈ step (j + 1)` for
`y ∈ step j`. It comes with coordinates `coord j : H → V j` into additive groups. On
`step j` they are additive, vanish exactly on `step (j + 1)`, and reach every vector of
`V j`. They identify the layer \(H_j/H_{j+1}\) with \(V_j\).

Fix endomorphisms \(\beta, \alpha\) of \(H\) that preserve every step (`Preserves`) and
commute. The defect of a point \(y\) is \(y^{-1}\beta(y)\), and \(\nu\) acts on \(y\) by
\(y \mapsto \alpha(\nu)^{-1}\, y\, \beta(\nu)\). `TwistFixable β α j` says: every \(y\) whose
defect lies in \(H_j\) is moved to a \(\beta\)-fixed point by the action of some \(\nu \in H_j\).

The main theorem `twistFixable` assumes that every layer \(V_j\) is a finite-dimensional
\(\mathbb{Q}\)-vector space and that the two fixed-point properties hold:

- \(\beta(x) = x\) whenever \(\alpha(x)^{-1}\beta(x)\) is \(\beta\)-fixed;
- \(\beta(x) = x\) whenever \(x^{-1}\beta(x)\) is \(\beta\)-fixed.

Under these assumptions `TwistFixable β α j` holds for every \(j\). If `step 0` is all of
\(H\), every point of \(H\) can therefore be moved to a \(\beta\)-fixed point.

## Proof

The results are proved in this order:

- `coord_one` and `coord_inv`: the coordinates send \(1\) to \(0\) and inverses to negatives.
- `coord_conj`: an element of step \(j\) is central modulo step \(j+1\). The conjugate
  \(xyx^{-1}\) is the commutator \(xyx^{-1}y^{-1}\), whose coordinate is zero, times \(y\).
- `exists_layerMap`: an endomorphism preserving the series induces an additive map on each
  layer. Elements of step \(j\) with equal coordinates differ by an element of step \(j+1\),
  and this property is preserved. The additive map is \(\mathbb{Q}\)-linear by
  `AddMonoidHom.toRatLinearMap`.
- `commute_layerMap`: commuting endomorphisms have commuting layer maps \(A\) and \(B\).
- `twist_defect`: the defect of a twisted translate is computed on the layer. If the defect
  \(z\) of \(y\) lies in \(H_j\), and \(\nu \in H_j\) has coordinate \(v\), then the
  defect of \(w = \alpha(\nu)^{-1} y \beta(\nu)\) lies in \(H_j\). Its coordinate is
  \(q(z) + (B - 1)(B - A)v\). The proof rewrites the defect as the product
  \(\beta(\nu)^{-1} \cdot y^{-1}\alpha(\nu)\beta(\alpha(\nu))^{-1}y \cdot z \cdot
  \beta(\beta(\nu))\) and applies `coord_conj` to the middle factor.

The inductive step is `twistFixable_of_succ`, from \(j+1\) to \(j\). It uses
`TwistFixable` at \(j+1\) both for \(\alpha\) and for the identity.

1. *Injectivity on the non-unipotent part.* If \(Bv = Av\), choose \(\nu \in H_j\) with
   coordinate \(v\). Then \(e = \alpha(\nu)^{-1}\beta(\nu)\) lies in \(H_{j+1}\). The
   statement at \(j+1\) for \(\alpha\) gives \(\nu' \in H_{j+1}\) such that
   \(\alpha(\nu\nu')^{-1}\beta(\nu\nu')\) is \(\beta\)-fixed. By the first fixed-point
   property, \(\nu\nu'\) is \(\beta\)-fixed, so \(Bv = v\).
2. *Linear algebra* (`exists_pow_sub_one_eq_zero`). Write \(f = B - 1\) and choose
   \(n \ge 1\) with \(V = \ker f^n \oplus \operatorname{range} f^n\). This is Fitting's
   decomposition, `LinearMap.eventually_isCompl_ker_pow_range_pow`. The map \(f(B - A)\)
   preserves \(\operatorname{range} f^n\) and is injective there: step 1 and the
   injectivity of \(f\) on \(\operatorname{range} f^n\) show this. Finite-dimensionality
   makes it surjective there. So for every \(d\) there is a \(v\) with
   \(f^n(d + f(B-A)v) = 0\).
3. *Descent through the unipotent part* (`mem_succ_of_pow_sub_one`). The claim is that a
   defect whose coordinate is killed by \(f^i\) lies in \(H_{j+1}\). The proof is by
   induction on \(i\), applying the claim to the defect of the defect, whose coordinate
   is \(f\) of the original one. Once that defect lies in \(H_{j+1}\), the statement at
   \(j+1\) for the identity and the second fixed-point property show that the original
   defect has the form \(\nu\beta(\nu)^{-1}\) with \(\nu \in H_{j+1}\).
4. Apply step 2 to the coordinate of the defect of \(y\), and use `twist_defect` to
   realize the correction by some \(\nu \in H_j\). Step 3 places the new defect in
   \(H_{j+1}\). The statement at \(j+1\) for \(\alpha\) then gives \(\nu'\), and
   \(\nu\nu'\) works.

`twistFixable` runs the step downwards from the trivial steps, where
`twistFixable_of_step_eq_bot` takes \(\nu = 1\). It proves the statements for \(\alpha\)
and for the identity together.
