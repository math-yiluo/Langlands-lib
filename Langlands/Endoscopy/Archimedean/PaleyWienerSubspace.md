# Extension from a complexified real subspace

Let $D\subset V=\mathbb C^n$ be a complex subspace stable under taking real parts. `IsSliceOn D r f` means that $f$ is entire on $D$ and the scalar estimates of `IsSlice` hold there in the induced metric. Write $w_{r,d,N}(z)=(1+d+\|z\|)^N\exp(-r\|\operatorname{Re}z\|)$.

Fix $0\le r<s$. `PaleyWienerSubspaceStatement` gives two conclusions.

* For every such $D$ there is a complex linear extension operator $E$ on all scalar functions on $D$. It preserves entirety. At every degree $N$ and every offset $d\ge 0$, a bound $w_{r,d,N}|f|\le B$ on $D$ implies $w_{s,d,N}|Ef|\le C_N B$ on $V$. The constants can be chosen in terms of $n,r,s,N$ alone.
* Suppose a finite group $W$ acts with the `ReflectionAction` data and a polynomial orbit kernel. Assume $H\subset W$ is a subgroup preserving $D$ and `LiftsPolynomials` holds there, so each ambient $H$-invariant polynomial agrees on $D$ with some $W$-invariant polynomial. Any $H$-invariant `IsSliceOn` function at radius $r$ then extends to a $W$-invariant `IsSlice` function at radius $s$.

This supplies ordinary extension for `PaleyWienerExtension` and hence an invariant extension criterion for the parameter spaces used in the compact type argument of Mœglin–Waldspurger, vol. 1, IV.3.4. Allowing an arbitrary increase of radius suffices for the union of spaces in IV.1.3. Delorme–Mezo, §8.1, Lemma 9, works with a fixed radius and additional root data. The statement here does not assert their fixed-radius conclusion or the uniform bounds for the invariant extension.
