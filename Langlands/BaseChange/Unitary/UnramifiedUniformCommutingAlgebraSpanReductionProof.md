# Proof of the reduction of the commuting algebra theorem

This file proves
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedUniformCommutingAlgebraSpanReduction`
(see [UnramifiedUniformCommutingAlgebraSpanReduction](UnramifiedUniformCommutingAlgebraSpanReduction.md))
as the theorem `unramifiedUniformCommutingAlgebraSpanReduction`.

## Auxiliary declarations

- `one_mem_unramifiedStabilizer`, `inv_mem_unramifiedStabilizer`: the stabilizer
  `χ.stabilizer` of an unramified character contains \(1\) and is closed under inverses. With
  `mul_mem_stabilizer` (from `UnramifiedNormalizedIntertwinerReduction`) this gives the subgroup
  `unramifiedStabilizerSubgroup χ` of `B.W`, written \(\Gamma\) below.
- `stabilizerRepresentation`: a family `A : B.W → Endomorphism χ` with \(A(1)=\mathrm{id}\) and
  \(A(wv)=A(w)\circ A(v)\) on the stabilizer defines a representation
  \(\sigma : \Gamma\to\operatorname{End}_{\mathbb C} I(\chi)\), \(\gamma\mapsto A(\gamma)\).
- `endomorphism_asAlgebraHom_apply`: an equivariant endomorphism commutes with the action of
  every element of the group algebra \(\mathbb C[G]\) (induction on the element).

## Proof of `unramifiedUniformCommutingAlgebraSpanReduction`

Fix a unitary unramified \(\chi\) and a family \(A\) uniformly normalized on the stabilizer.

1. **Representation of \(\Gamma\).** The input `UnramifiedUniformSelfIntertwinerOne` gives
   \(A(1)=\mathrm{id}\) and the cocycle input gives \(A(wv)=A(w)\circ A(v)\) for
   \(w,v\in W_\chi\), so `stabilizerRepresentation` applies. Through `Module.compHom` along
   \(\sigma\), \(V=I(\chi)\) becomes a \(\mathbb C[\Gamma]\)-module, with
   \(\mathrm{of}(\gamma)\cdot v=A(\gamma)v\) and compatible \(\mathbb C\)-scalars. The finiteness
   input makes \(\Gamma\) finite, so by Maschke's theorem (Mathlib's instance
   `IsSemisimpleModule k[G] V` in `Mathlib.RepresentationTheory.Maschke`) \(V\) and all its
   \(\mathbb C[\Gamma]\)-submodules have \(\mathbb C[\Gamma]\)-stable complements.

2. **Every equivariant \(\varphi\) commutes with every \(\mathbb C[\Gamma]\)-linear
   \(g : V\to V\).** Given \(v\), choose by smoothness an open subgroup \(H\) of the level
   fixing \(v\), \(g v\) and \(g(\varphi v)\); then \(\varphi v\) is also \(H\)-fixed. The space
   \(F=V^H\) is a \(\mathbb C[\Gamma]\)-submodule (the action of \(\mathbb C[\Gamma]\) commutes
   with \(G\)). Let \(P : V\to F\) be the \(\mathbb C[\Gamma]\)-linear projection along a
   complement (`Submodule.projectionOnto`) and \(L=P\circ g\), viewed as a \(\mathbb C\)-linear
   map \(V\to V\). Then \(L\) maps \(F\) into \(F\), commutes with every \(A(w)\),
   \(w\in W_\chi\), and \(L x = g x\) whenever \(g x\in F\). The Fourier image input gives
   \(c\in\mathbb C[G]\) with \(\pi(c)=L\) on \(F\), hence
   \(\varphi(g v)=\varphi(L v)=\varphi(\pi(c)v)=\pi(c)\varphi(v)=L(\varphi v)=g(\varphi v)\).

3. **Jacobson density.** By step 2, \(\varphi\) is linear over
   \(\operatorname{End}_{\mathbb C[\Gamma]}V\). Mathlib's `jacobson_density` for the semisimple
   module \(V\) gives, for every finite set \(s\subset V\), an \(r\in\mathbb C[\Gamma]\) with
   \(\varphi(m)=r\cdot m\) for \(m\in s\).

4. **Gluing.** For a finite \(s\) let \(K(s)\subseteq\mathbb C[\Gamma]\) be the subspace of
   elements killing \(s\). Since \(\mathbb C[\Gamma]\) is finite-dimensional, choose \(s_0\)
   minimizing \(\dim K(s_0)\) (`Nat.find`) and \(r_0\) for \(s_0\) as in step 3. For any \(v\),
   take \(r_1\) for \(s_0\cup\{v\}\). Then \(K(s_0\cup\{v\})\subseteq K(s_0)\) with equal
   dimension, so they are equal; \(r_1-r_0\in K(s_0)\) and therefore kills \(v\), so
   \(\varphi(v)=r_1\cdot v=r_0\cdot v\).

5. **Span.** By induction on \(r\in\mathbb C[\Gamma]\), the operator \(v\mapsto r\cdot v\) is an
   element of \(\operatorname{span}_{\mathbb C}\{A(w) : w\in W_\chi\}\): \(\mathrm{of}(\gamma)\)
   acts as \(A(\gamma)\), and sums and scalar multiples stay in the span. Applied to \(r_0\),
   this shows that \(\varphi\) lies in the span. Since \(\varphi\) was arbitrary, the span is
   everything.
