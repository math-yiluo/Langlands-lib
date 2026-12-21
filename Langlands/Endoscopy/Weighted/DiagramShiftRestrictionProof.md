# Restriction with the transpose action on cocharacters

[`diagramShiftRestriction`](DiagramShiftRestrictionProof.lean) proves
[`DiagramShiftRestrictionStatement`](DiagramShiftRestriction.md) by reducing
to [`diagramForwardShiftRestriction`](DiagramForwardShiftRestrictionProof.md).
The reduction uses the compatibility hypotheses of the given `DiagramEllipticFace`.
It makes no assertion that every Weyl element acts as an involution.

## Reading the face with the inverse Weyl element

Let $u$ denote `E.w`, $a$ its permutation of roots, $U$ its action on
characters, and $U^t$ its transpose on cocharacters. The `inner` identity
of `E` uses $U^t$. This is precisely the forward action on cocharacters of
$u^{-1}$, since the forward action uses the inverse transpose. We keep the
face, its defining cocharacter, and the smaller inner data unchanged.
Three compatibilities need verification.

* For a root $i$ of the Levi, put $k=\mathrm{E.face.index}(i)$. The lemma
  `root_transpose` gives $\alpha_k(U^t y)=\alpha_{a(k)}(y)$. Write
  $y=\mathrm{I.inner}(z)$ and use `E.inner` and `face_root` to express the
  left side as the value of root $i$ on `E.small.inner z`. The two
  `ambientRoot` identities and `E.ambient` identify this value with
  $\alpha_{a^{-1}(k)}(y)$. Since `I.inner` is onto, perfectness of the
  pairing and injectivity of the root embedding give $a(k)=a^{-1}(k)$
  (`index_eq`).
* The last equality gives the ambient index formula for $u^{-1}$. It also
  gives the root formula. Indeed, for $k$ the face index of a root in the
  image of `E.small.index`, `E.roots` writes $k=a(j)$ for the corresponding
  index $j$ in the larger group. Thus $a(k)=a^{-1}(k)=j$, as required.
* The lemma `pull` pairs both character pullbacks with every endoscopic
  cocharacter. The pairing identities for the two inner comparisons and
  the face, together with `E.inner`, move $U^t$ to $U$ on characters.
  Perfectness gives equality of the pullbacks. This is the pullback
  formula for the inverse Weyl element.

These equalities define `DiagramShiftRestrictionProof.forward`. Its
centralizer and ellipticity conditions are unchanged because the face
and smaller inner data are unchanged.

## Returning to the transpose action

Apply the forward restriction theorem to this face. Retain its Levi,
covering square, preimage equality, restricted shift, root comparison and
central map. If $v$ is the resulting Weyl element downstairs, use $v^{-1}$
for the transpose formulation. The permutation identity for $v$ intertwines
its action with $a^{-1}$, so the inverse permutation intertwines with $a$.
The transpose of $v^{-1}$ is the forward action of $v$ on cocharacters.
This gives the required `inner` identity with the very same smaller shift.
