# Matrix coordinates for smooth bi-finite test functions

`Langlands.RealReductive.Bridge.ClozelMatrixTestStatement` concerns any linear real reductive group realized in the real algebra `Unit → Mₙ(ℂ)`. Suppose `f` is smooth in the exponential charts, compactly supported, and the translates `g ↦ f(k g k′)` for `k,k′ ∈ K` span a finitely generated complex subspace. For every complex `a`, the function `a f` has compact support and extends to a globally smooth function on all complex matrix entries. Its two-sided translates by the same maximal compact subgroup span a finite-dimensional space. The statement places no support constraint on the ambient extension.

This is an internal comparison of `EulerPoincareOrbitalStatement` with `ClozelRealPlace.IsTestFunction` and `ClozelRealPlace.IsBiFinite` in `HarrisClozelRealPlaceInputs`. The comparison applies to both the unitary and complex groups. Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)* (1991), §3.4, printed p. 118, uses smooth compactly supported `K`-finite tests for association in (3.19). The matrix extension is a consequence of the Library's choice of coordinates and is not asserted there.

Source `clozel-1991-selfdual-galois`, SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
