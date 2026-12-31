# Common Hecke indices of a graded translation

`heckeIndexReduction` deduces the single-field `HeckeIndexStatement` from
`FacetKPLatticeStatement`, `IwahoriWeylLiftStatement` and `AlcoveStepStatement`.
The applications are in the inherited chart of `HeckeIndexStatement` with
its invariant frame, base position and bounds `WaldspurgerGood N (ringChar k)`
and `Module.finrank ℤ D.X ≤ N`. The index
choices are motivated by Waldspurger, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées*, Ann. Inst. Fourier 59
(2009), §§3.7–3.9 and the proof of Proposition 4.5, pp. 1779–1782. The
formal statement prescribes maps on all grades as well as a central height.
The proof constructs lifts and uses their actions on the geometric bounds
to identify both kinds of data.

## Alcove indices

`Inherited.exists_alcove_index` uses induction on the number of walls
separating the regular position from the base alcove point. The set is
finite by local finiteness on a segment. At distance zero any intersection
with a wall would separate the two regular endpoints, so the identity works.
At positive distance an alcove step reduces the number by one. A lift of the
step preserves regularity. After applying the induction hypothesis at the
new point, the inverse lift transports the resulting same-alcove relation
back to the original point.

## Construction

1. `FacetHeckeAdapted` gives the adapted point $c_0$, the lower alcove
   point $p_1$ at $v$, and an auxiliary incident alcove point at $v'$.
2. `Inherited.At.exists_index_lift` uses the last two points to write the
   translation as $m=h x$. The lift $h$ of $n$ has the prescribed root
   displacement and projected height, and $x$ belongs to the compact at $v$.
3. `FacetHeckeTwisted` supplies $p_2$ by pulling back the adapted direction
   under the linear part of $n$. `Inherited.At.exists_residual_indices`
   applies the two-alcove Bruhat decomposition at $v$ to $x$ between $p_2$
   and $p_1$. This gives the motion $n'$ fixing $v$ and a factorization of
   the specified grade maps through the simultaneous stabilizers.
4. Choose $n_1,n_2$ carrying the base alcove to the alcoves of $p_1,p_2$ by
   the induction above. Apply `Chart.Realizes.translation_mul_spherical` to
   $n n_2$, the product occurring in `Transport.Indexes`. Its displacement
   at $v_0$ is the translation vector $l_4$ and the remaining factor $n_5$
   fixes $v_0$. The height equality for $n$ comes from step 2.
