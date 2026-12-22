# Face weights and heights restricted to the Levi of a face

The module `Langlands.Endoscopy.Weighted.FacetFaceLevi` states `FaceLeviStatement`. It does not
prove it.

## Source

Waldspurger, *Endoscopie et changement de caractéristique : intégrales orbitales pondérées*,
Ann. Inst. Fourier 59 (2009), §5.3, proof of Lemme 5.1 (pp. 1787–1790). In the term indexed by
`Σ_Q` the proof uses `v^Q_M(l) = v^L_M(l)` for `l ∈ L_d`. For a face `Σ_{Q'} ≠ Σ_Q` it decomposes
`T_X\L_d` into cells `T_X\(Q'_d ∩ L_d) n_F L_{d,v}` (Lemme 3.11), writes `l = l'u'yn_F` with
`l' ∈ L'_d` and `u'` in the unipotent radical `U'_d` of `Q'_d ∩ L_d`, and uses

- `v^{Q'}_M(l'u'yn_F) = v^{Q'}_M(l'y)` and
  `H_{Q'_d}(l'u'yxn_F) = H_{L'_d}(l') + H_{Q'_d}(yx)` (p. 1788),

after which it applies the induction hypothesis to the weight `v^{Q'}_M(l'y)` of the group `L_d`,
that is to the parabolic `Q'_d ∩ L_d` of `L_d`.

## The statement

Fix the data of `FaceSplittingStatement`, a rational parabolic `J` of the ambient group `G` with
Levi `L` of roots `T`, and a slice `L : J.Slice s v d`. The slice carries
`L.parabolics : LocalParabolics J.model J.j`, all rational parabolics of `L` with Levi `M`, with
heights taken with respect to `J.model.integralPoints`, the integral points of `G` lying in
`L(F)` (field `compact` of `Inherited.Parabolic`). Its ambient datum is `L.inherited`, with group
`L` and the same Levi `M`.

1. **Top face.** For every `g ∈ L(F)`,
   `J.faceWeight (J.l g) = arthurWeight volume (L.parabolics.vertex (Y.M.project t e Y.height T) g)`.
   The left side is the Arthur hull, in the relative flat of `M` in `L`, of the projected negative
   heights `-H_P(g)` of the parabolics `P` of `G` with Levi `M` contained in `Q` (after
   translating one vertex to the origin, which does not change the volume), that is `v^Q_M(g)`.
   The right side is the hull of the heights `-H_{P_L}(g)` of all parabolics `P_L` of `L` with
   Levi `M`, that is `v^L_M(g)`.

2. **Lower faces.** For every rational parabolic `K : Y.Parabolic T' q'` of `G` whose Levi `L'`
   has roots `T' ⊆ T`, there is `J₂ : L.inherited.Parabolic T' (q' ∩ T)`, a rational parabolic of
   `L` with Levi of roots `T'` and roots `q' ∩ T` (the intersection `Q' ∩ L`), such that

   - `K.faceWeight (J.l g) = J₂.faceWeight g` for `g ∈ L(F)` (`v^{Q'}_M(g) = v^{Q' ∩ L}_M(g)`);
   - `K.heightVector (J.l g)` and `J₂.heightVector g` are the same vector of `V` for `g ∈ L(F)`
     (`H_{Q'}(g) = H_{Q' ∩ L}(g)`);
   - for every point `b` of `J₂.Q.P` and every `g ∈ G(F)`, the vector of
     `K.heightVector (J.l (J₂.Q.p b) * g)` is that of `J₂.heightVector (J₂.Q.p b)` plus that of
     `K.heightVector g` (`H_{Q'}(pg) = H_{Q' ∩ L}(p) + H_{Q'}(g)` for `p ∈ (Q' ∩ L)(F)`).

   The two heights lie in the flats `t.flat e T'` and `s.flat e T'` of the two transports; both
   are subspaces of `V`, so the statement compares their vectors in `V`.

3. **Levis of `L`.** For a rational parabolic `q₁ : H ⟶ L` with rational Levi `i₁ : L₁ ⟶ H`,
   there is a rational parabolic `q : Q ⟶ G` with a rational Levi `i : L₁ ⟶ Q` such that
   `i ≫ q = i₁ ≫ q₁ ≫ J.l` (the parabolic `Q₁U_Q` of `G`). The proof of Lemme 5.1 uses this to
   regard the Levi data of the correction terms produced inside `L_d` as Levi data of `G`.

The hypotheses `WaldspurgerGood N (ringChar k)`, `Module.finrank ℤ D.X ≤ N`, `t.Invariant e` and
`t.Position v₀` are those of `FaceSplittingStatement`, which produces the faces `K`.

## Why it holds

For `Q'` with Levi `L' ⊆ L`, the intersection `Q' ∩ L` is a parabolic of `L` with Levi `L'`, and
its unipotent radical is `U_{Q'} ∩ L`. The map `P ↦ P ∩ L` is a bijection from the parabolics of
`G` with Levi `M` contained in `Q'` onto the parabolics of `L` with Levi `M` contained in
`Q' ∩ L`: both sets correspond to the parabolics of `L'` with Levi `M`. For `g ∈ L(F)` write
`g = pk` with `p ∈ (P ∩ L)(F)` and `k ∈ K ∩ L(F)`; then `p ∈ P(F)` and `k ∈ K`, so
`H_P(g) = H_M(p) = H_{P ∩ L}(g)`. The two families of vertices therefore have the same set of
values, and the Arthur hull depends only on that set. The same argument with `Q'` in place of `P`
gives the heights of `Q'`. For `p ∈ (Q' ∩ L)(F) ⊆ Q'(F)`, `H_{Q'}(pg) = H_{L'}(p) + H_{Q'}(g)`,
and `H_{L'}(p) = H_{Q' ∩ L}(p)`. The top face is the case `Q' = Q`, where `Q ∩ L = L` and every
parabolic of `L` with Levi `M` occurs.
