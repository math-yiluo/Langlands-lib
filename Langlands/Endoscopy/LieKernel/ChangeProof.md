# The pointwise kernel under changes of Fourier phase and torus measures

The module `Langlands.Endoscopy.LieKernel.ChangeProof` proves the Library statement
`Langlands.Endoscopy.LieKernel.KernelChangeStatement` (module
`Langlands.Endoscopy.LieKernel.Change`) in its full universe:
```
theorem kernelChange : KernelChangeStatement.{u}
```

## The statement

Let $F$ be a nonarchimedean local field of characteristic zero, $G$ a connected
reductive group over $F$ with Lie algebra $\mathfrak g$, and let $P$, $Q$ be normalized
kernels (`Kernel.IsKernel`) for the Fourier pairings $(\psi,B)$ and $(\psi',B')$. The
statement asserts:

1. there is a unique $F$-linear automorphism $\tau$ of $\mathfrak g$ with
   $\psi'(B'(v,w))=\psi(B(v,\tau w))$ for all $v,w$;
2. for this $\tau$: it commutes with the adjoint action of $G(F)$; there is a function
   $r>0$ on the regular locus such that for regular $x$, $\tau x$ is regular with the
   same rational torus, $r(x)=|\det(\tau|_{\mathfrak t_x})|_F^{1/2}$, the Cartan
   measures satisfy $dZ^Q_x=r(x)\,dZ^P_x$, and
   $r(x)\,|D(\tau x)|_F^{1/2}=|\det\tau|_F^{1/2}\,|D(x)|_F^{1/2}$;
3. if the torus measures change by $dh^Q_x=c(x)\,dh^P_x$ with $c>0$, then for regular
   $x,z$
   $$
   \hat\imath^Q(x,z)=\frac{c(z)\,r(x)}{c(x)\,r(z)}\;\hat\imath^P(\tau x,z).
   $$

## The proof

`kernelChange` is the theorem
`ChangeReduction.kernelChange_of` (module `Langlands.Endoscopy.LieKernel.ChangeReduction`)
applied to two theorems of the Library:

- `Langlands.Endoscopy.LieKernel.fourier : FourierStatement` (module
  `Langlands.Endoscopy.LieKernel.FourierProof`), which supplies the change of self-dual
  measures under a change of bicharacter and the Fourier transform of test functions
  under such a change;
- `Langlands.Endoscopy.LieKernel.RegularLocusProof.regularLocus :
  RegularLocusStatement` (module `Langlands.Endoscopy.LieKernel.RegularLocusProof`), of
  which the proof uses the clause that every $y$ near a regular $x$ is regular, has
  $|D(y)|_F^{1/2}=|D(x)|_F^{1/2}$, and admits $g\in G(F)$ sending the torus of $x$ to
  that of $y$ (`SendsTorus`).

The supporting modules are:

- `Langlands.Endoscopy.LieKernel.ChangeAutomorphism`: existence and uniqueness of
  $\tau$ (clause 1) and its equivariance under $G(F)$;
- `Langlands.Endoscopy.LieKernel.ChangeAdjoint`: $\tau$ commutes with the adjoint
  representation of the group scheme, by density of rational points, hence with the
  Lie bracket and with element centralizers;
- `Langlands.Endoscopy.LieKernel.ChangeCartan`: $\tau$ preserves regularity, Cartan
  subspaces and rational tori, and the determinant identity for $r$;
- `Langlands.Endoscopy.LieKernel.ChangeMeasures`: nondegeneracy of the restricted form
  on a Cartan subspace and the law $dZ^Q_x=r(x)\,dZ^P_x$;
- `Langlands.Endoscopy.LieKernel.ChangeReduction`: the change of the orbital
  integrals, of the self-dual measure of $\mathfrak g$ and of the normalization, and the
  pointwise law of clause 3, assembled in `ChangeReduction.kernelChange_of`.

Their Markdown pages describe the arguments in detail.
