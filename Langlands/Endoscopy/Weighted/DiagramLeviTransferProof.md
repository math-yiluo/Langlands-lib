# Proof of the Levi transfer across the diagram isogeny

`Langlands.Endoscopy.Weighted.diagramLeviTransfer` proves
[`DiagramLeviTransferStatement`](DiagramLeviTransfer.md) for all based data
$D,E,F,A,B$ and every finite group $\Gamma$. This is the passage from the
diagram of maximal tori to the corresponding Levi subsystems in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§5.3 and 6.3, pp. 151,
161–162 and 170 (`waldspurger-2009-twisted-weighted-fl`). The proof uses three results of
the Library:

* `diagramRootScale`, the proof of
  [`DiagramRootScaleStatement`](DiagramRootScale.md): for each index $i$ of
  $A$ the multiplier $k_i$ of the root table is positive and
  $\pi f e_2(\beta_i^\vee)=k_i\,e_1(\alpha_i^\vee)$;
* `diagramIsogeny`, the proof of
  [`DiagramIsogenyStatement`](DiagramIsogeny.md), used with $\Gamma$ in the
  universe `Type`;
* `standardCorootFace`, the proof of
  [`StandardCorootFaceStatement`](StandardCorootFace.md).

Notation: $\pi,f,e_1,e_2$ are the maps of `DiagramTorusMaps`; for an index $i$
of $A$, $\alpha_i,\alpha_i^\vee$ are the root and coroot of $A$, and
$\beta_i,\beta_i^\vee$ those of $B$ at `matchRoot i`. The rationalization
$y\mapsto 1\otimes y$ is `ratMap`.

## The real coroot tests

`DiagramLeviTransferProof.real_test` proves the first conjunct. For a root
table $P$, a real direction $r:Y_E\to\mathbb R$ and an index $i$, rewrite
$\pi f e_2(\beta_i^\vee)$ as $k_i\,e_1(\alpha_i^\vee)$. Since $r$ is additive,
$r(k_i\,e_1(\alpha_i^\vee))=k_i\,r(e_1(\alpha_i^\vee))$, and this real number
vanishes exactly when $r(e_1(\alpha_i^\vee))$ does, because $k_i\neq 0$.

`image_firstLevi` deduces that `matchRoot` carries `firstLevi R` onto
`secondLevi R` for every subspace $R$ of real directions: since `matchRoot` is
a bijection, it suffices that $i$ lies in the first set exactly when
`matchRoot i` lies in the second, and both conditions are the tests above
quantified over $r\in R$.

## The isogeny and the common action

For the second conjunct fix $R$ and `C : DiagramLeviData T Γ R`.
`diagramIsogeny`, applied to the root table `C.table` and the conditions
`C.semisimple₁` and `C.semisimple₂`, gives an isogeny $\psi$ with
`IsDiagramIsogeny C.table ψ`, in particular

$$
  \psi_*(\alpha_i^\vee)=k_i^{-1}\beta_i^\vee,\qquad
  \psi^*(\beta_i)=k_i^{-1}\alpha_i .
$$

Its action clause, applied to `C.first`, `C.second` and `C.actions`, gives a
common action $\rho$ whose two components are `C.first` and `C.second`.

## The Levi pair

The Levi pair has first set `T.firstLevi R` and second set `T.secondLevi R`.

* `levi₁` is `C.levi`, rewritten along $\rho_1=$ `C.first`.
* `levi₂`, the defining cocharacter. By `image_firstLevi` the second set is
  the image of the first. `C.levi` gives $y_0\in Y_A$ whose first Levi is
  $\{i:\langle\alpha_i,y_0\rangle=0\}$. `exists_int_smul_eq` clears
  denominators: from `IsLocalizedModule.surj` there are a nonzero integer $s$
  and $y\in Y_B$ with $s\,\psi_*(1\otimes y_0)=1\otimes y$. In
  `levi_second`, `pairing_ratMap`, the transpose identity of $\psi$ and the
  formula for $\psi^*(\beta_i)$ give, in $\mathbb Q$,

  $$
    \langle\beta_i,y\rangle
      =s\,\langle\beta_i,\psi_*(1\otimes y_0)\rangle
      =s\,\langle\psi^*\beta_i,1\otimes y_0\rangle
      =s\,k_i^{-1}\langle\alpha_i,y_0\rangle .
  $$

  As $s\neq0$ and $k_i\neq0$, `matchRoot i` lies in
  $\{j:\langle\beta_j,y\rangle=0\}$ exactly when $i$ lies in the first Levi.
* `levi₂`, stability. By `stable_second` and the condition `intertwine` of
  `DiagramBasedActions`, $b(\gamma)$ applied after `matchRoot` equals
  `matchRoot` applied after $a(\gamma)$, so the image of an
  $a(\gamma)$-stable set is $b(\gamma)$-stable. The first set is stable by
  `C.levi`.
* `roots` and `coroots` follow from `DiagramIsogeny.carriesLines_of`, with the
  matching `matchRoot` or its inverse and the nonzero scales $k_i^{-1}$ from
  the formulas for $\psi^*$ and $\psi_*$. Under `matchRoot` the first set
  goes onto the second (`image_firstLevi`), and under its inverse the second
  goes onto the first.

The fields `firstLevi` and `secondLevi` of the transfer hold by definition.

## The standard pair

`standardCorootFace M` has two parts. Its first part turns the chamber face
`C.chamber`, that is `LeviCorootFace A (T.firstLevi R)`, into
`StandardLeviCoroots A M.first`. Its second part is applied to the bijection
`matchRoot`, which sends the simple indices of $A$ onto those of $B$
(`C.table.based`), with the positive scales $k_i^{-1}$ of
$\psi_*(\alpha_i^\vee)=k_i^{-1}\beta_i^\vee$ on the simple coroots ($k_i>0$ by
`diagramRootScale`). It turns `StandardLeviCoroots A M.first` into
`StandardCorootPair M`, the field `standard`.
