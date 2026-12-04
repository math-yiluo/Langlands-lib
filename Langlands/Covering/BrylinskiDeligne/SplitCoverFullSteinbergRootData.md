# Root data for the simple-coroot comparison from the full Steinberg group

Let \(G\) be a pinned split connected reductive group over an arbitrary field
\(k\), with pinned maximal torus \(T\) and pinning `p : SplitPinning G`. Write
\(C\to D\to G\) for the simply connected cover of the derived group followed by
its inclusion (`IsSimplyConnectedDerivedCover d π`), and fix a compatible based
pinning `q : p.DerivedCoverPinning d π h` of \(C\), whose torus is identified
with the scheme-theoretic preimage \(T_{\mathrm{sc}}\) of \(T\). Fix Chevalley
Lie data `CD` and a Chevalley model `M` of `q.pinning`, and write
\(\mathrm{St}\) for the full Steinberg group
`FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)`, with the
relations (A), (B) and (B′) imposed together, and
\(\mathrm{pr}:\mathrm{St}\to C(k)\) for
`pinnedFullSteinbergProjection q.pinning M`. No hypothesis on the root system
of \(C\) is made: it may be reducible and may have components of rank one.

The module `Langlands.Covering.BrylinskiDeligne.SplitCoverFullSteinbergRootData`
builds the structure `SplitCoverCorootComparison.RootData` of the module
`Langlands.Covering.BrylinskiDeligne.SplitCoverCorootComparison` (a central
extension of \(C(k)\) by Milnor \(K_2(k)\) with lifts of the simple-coroot
points and an action of \(T(k)\) satisfying explicit laws) from
\(\mathrm{St}\), as the pushout of \(\mathrm{St}\) along a homomorphism from the
kernel of \(\mathrm{pr}\) to \(K_2(k)\). The construction is that of
`SplitCoverSteinbergRootData.KernelData.rootData` in the module
`Langlands.Covering.BrylinskiDeligne.SplitCoverSteinbergRootData`, with the full
Steinberg group (module `Langlands.Covering.BrylinskiDeligne.FullSteinbergGroup`
and its pinned projection in
`Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergProjection`) in place
of the Steinberg group `SteinbergGroup k (chevalleySteinbergData CD r)` of one
rank branch \(r\). That Steinberg group imposes either (B′) or (B) but not
both, so for a root system with components of rank one and components of
higher rank neither branch has the relations of every component; the full
Steinberg group has them.

The module takes the following as hypotheses: that \(\mathrm{pr}\) is a
universal central extension, the homomorphism on the kernel and its values,
the injectivity statement below, and the proposition
`SplitPinning.DerivedCoverRootEquivarianceStatement`. It does not prove these
hypotheses.

## Matched roots and the ambient torus action

The module reuses from `SplitCoverSteinbergRootData` the matched roots
`ambientRoot q a` (the root \(\alpha_G\) of \(G\) with index
`q.indexEquiv a`), the root scalars `ambientTorusRootCharacters q r t` of a
point \(t\in T(k)\), and their value at the image of a point of the torus of
\(C\) (`ambientTorusRootCharacters_map`).

`ambientFullTorusRootCharacters q t` is the family of root scalars
`ambientTorusRootCharacters q .atLeastTwo t`, viewed as an element of
`fullRootCharacters`, the compatible functions of the full presentation
(defined in `FullSteinbergGroup` as those of the rank branch at least two).
Its value at a root index \(a\) is `p.charEval (ambientRoot q a) t`
(`ambientFullTorusRootCharacters_apply`).

`ambientFullSteinbergTorusAction q` is the resulting action of \(T(k)\) on
\(\mathrm{St}\) through `FullSteinbergGroup.characterAction`, so that
\(x_a(c)\mapsto x_a(\alpha_G(t)c)\) on the root generators
(`ambientFullSteinbergTorusAction_rootGenerator`).

- `ambientFullSteinbergTorusAction_map`: at the image in \(T(k)\) of a point
  \(s\) of the torus of \(C\), the action is the pinned torus action
  `pinnedFullSteinbergTorusAction q.pinning s` of \(C\).
- `ambientFullSteinbergTorusAction_torusWord`: with \(c=\alpha_G(t)\) and the
  torus word \(h_a(x)=w_a(x)w_a(-1)\) of `FullSteinbergGroup.torusWord`,
  \[ t\cdot h_a(x)=d_a(x,c)^{-1}\,h_a(x),\qquad
     d_a(x,y)=h_a(x)h_a(y)h_a(xy)^{-1}, \]
  where \(d_a\) is `FullSteinbergGroup.torusDefect`.
- `ambientFullSteinbergTorusAction_torusDefect`:
  \(t\cdot d_a(x,y)=d_a(x,c)^{-1}d_a(x,cy)\).

These two identities follow from \(t\cdot h_a(x)=h_a(cx)h_a(c)^{-1}\)
(`FullSteinbergGroup.characterAction_torusWord`) by rearranging the words.

## Hypotheses on the full Steinberg group

`torusDefect_mem_ker` shows that every torus defect \(d_a(x,y)\) lies in the
kernel of \(\mathrm{pr}\) (`pinnedFullSteinbergProjection_torusDefect`).

For a Weyl-invariant quadratic form \(Q\) on the cocharacters of \(T\)
(`WeylInvariantQuadraticForm p`), the structure `FullKernelData q M Q`
consists of:

- `universal`: \(\mathrm{pr}\) is a universal central extension
  (`IsUniversalCentralExtension`);
- `symbol`: a homomorphism \(\phi:\ker\mathrm{pr}\to K_2(k)\);
- `symbol_torusDefect`: for every root \(a\) of \(C\), not only the simple
  ones, \(\phi(d_a(x,y))=\{x,y\}^{Q(\alpha_G^\vee)}\), where
  \(\alpha_G^\vee\) is the coroot of \(G\) with index `q.indexEquiv a`;
- `torusDefect_injective`: the projection `pinnedFullTorusDefectProjection`
  from the full torus-defect quotient `FullTorusDefectQuotient` (the full
  presentation with the torus relations (C) added) to \(C(k)\) is injective.

`ker_le_closure` derives from `universal` and `torusDefect_injective` that the
kernel of \(\mathrm{pr}\) is generated as a subgroup by the torus defects. By
`ker_pinnedFullSteinbergProjection_of_injective` (which rests on
`FullSteinbergGroup.ker_toTorusDefectQuotient`, the kernel of the quotient map
to `FullTorusDefectQuotient`) the kernel is the normal closure of the torus
defects. The kernel is central, so the subgroup generated by the defects is
normal and contains that normal closure.

## The pushout

For `K : FullKernelData q M Q`, `K.steinbergExtension` is \(\mathrm{St}\) as a
central extension of \(C(k)\) by \(\ker\mathrm{pr}\). `K.Cover` is its central
pushout along \(\phi\) (`CentralPushout`, with \(\phi\) viewed in the centre of
\(K_2(k)\) as `K.centerSymbol`), and `K.extension` is the resulting extension
of \(C(k)\) by \(K_2(k)\) (`centralPushoutExtension`). `K.fromSteinberg` is the
map \(\mathrm{St}\to\) `K.Cover`.

- `fromSteinberg_ker`: an element \(z\) of the kernel maps to the image of
  \(\phi(z)\).
- `extension_rightHom_fromSteinberg`: the projection of `K.Cover` to \(C(k)\)
  restricts to \(\mathrm{pr}\) on \(\mathrm{St}\).
- `inl_mem_center`: the image of \(K_2(k)\) is central.
- `exists_eq`: every element is a product of an element of the image of
  \(K_2(k)\) and the image of an element of \(\mathrm{St}\).
- `conj_inl_mul`: conjugation is unchanged by multiplying by such a central
  element.

## The torus action on the pushout

`torusAction_kernel` shows that the action of each \(t\in T(k)\) on
\(\mathrm{St}\) preserves the kernel of \(\mathrm{pr}\) and the values of
\(\phi\). By `ker_le_closure` it suffices to check this on the torus defects,
by induction over the subgroup they generate. On a torus defect, by
`ambientFullSteinbergTorusAction_torusDefect` and the bilinearity of the
symbol (`SteinbergSymbol.map_mul_right`),
\[ \phi\bigl(t\cdot d_a(x,y)\bigr)
   =\{x,c\}^{-Q(\alpha_G^\vee)}\{x,cy\}^{Q(\alpha_G^\vee)}
   =\{x,y\}^{Q(\alpha_G^\vee)}=\phi\bigl(d_a(x,y)\bigr). \]

`torusEndomorphism t` is the map of the pushout that is the identity on
\(K_2(k)\) and sends the image of \(g\in\mathrm{St}\) to the image of
\(t\cdot g\) (`centralPushoutLift`). The two maps commute elementwise
(`torusEndomorphism_comm`), and they agree on the kernel by
`torusAction_kernel` (`torusEndomorphism_agree`). `torusEndomorphism_inl` and
`torusEndomorphism_fromSteinberg` give its values. `torusEndomorphism_one`
and `torusEndomorphism_mul` follow from `centralPushout_hom_ext`, and
`torusAction` is the resulting homomorphism \(T(k)\to\mathrm{Aut}\)(`K.Cover`)
(`torusAction_apply`).

## Projection and inner-action laws

`derivedMap_torusAction` assumes
`SplitPinning.DerivedCoverRootEquivarianceStatement` and shows that, for every
\(g\in\mathrm{St}\), the images of \(t\cdot g\) and \(g\) in \(G(k)\) are
related by conjugation by \(t\). On a root generator this is
`SplitCoverSteinbergRootData.derivedMap_pinnedSteinbergRoot`:
\[ t\,\bigl(\pi d\bigr)\bigl(x_a(s)\bigr)\,t^{-1}
   =\bigl(\pi d\bigr)\bigl(x_a(\alpha_G(t)s)\bigr), \]
and the general case follows by `FullSteinbergGroup.hom_ext`.

`torusAction_scToTorus`: let \(s\in T_{\mathrm{sc}}(k)\) and let
\(g\in\mathrm{St}\) lie over the image of \(s\) in \(C(k)\). Then the action on
\(\mathrm{St}\) of the image of \(s\) in \(T(k)\) is conjugation by \(g\). By
`ambientFullSteinbergTorusAction_map` that action is the pinned torus action of
\(C\) at \(s\), which under universality is the unique lift of conjugation by
the image of \(s\) in \(C(k)\) (`pinnedFullSteinbergTorusAction_eq_liftAut`).
Conjugation by \(g\) is another such lift, so the two agree by
`IsUniversalCentralExtension.liftAut_unique`.

## The root data

`FullKernelData.rootData hR` is the structure
`SplitCoverCorootComparison.RootData q K.extension Q`, for a proof `hR` of
`SplitPinning.DerivedCoverRootEquivarianceStatement`. Its fields are as
follows.

- The kernel is central, by `inl_mem_center`.
- The lift of the simple root \(\alpha\) at \(x\) is the image of the torus
  word \(h_\alpha(x)\). It lies over the simple-coroot point
  \(\alpha^\vee_{\mathrm{sc}}(x)\) of \(C(k)\), by
  `pinnedFullSteinbergProjection_torusWord` and
  `SplitCoverCorootComparison.scInclusion_scCoroot`.
- Multiplication: \(h_\alpha(x)h_\alpha(y)=d_\alpha(x,y)h_\alpha(xy)\), and
  \(d_\alpha(x,y)\) maps to \(\{x,y\}^{Q(\alpha_G^\vee)}\) by
  `symbol_torusDefect`. This is the law
  \(h_\alpha(x)h_\alpha(y)=h_\alpha(xy)\,\{x,y\}^{Q(\alpha^\vee)}\) of
  `lift_mul`.
- The action is `torusAction`. Its projection law is
  `derivedMap_torusAction`, it fixes \(K_2(k)\) by `torusEndomorphism_inl`,
  and its value on a lift is `ambientFullSteinbergTorusAction_torusWord`
  together with `SplitCoverSteinbergRootData.KernelData.actionCoefficient_eq`,
  which writes the coefficient `SplitCoverCorootComparison.actionCoefficient`
  as \((\{x,\alpha_G(t)\}^{Q(\alpha_G^\vee)})^{-1}\).
- Inner action: for \(x=i(b)\,g\) over the image of
  \(s\in T_{\mathrm{sc}}(k)\), the action of the image of \(s\) in \(T(k)\)
  agrees with conjugation by \(x\). Both sides fix \(K_2(k)\), and on the
  image of \(\mathrm{St}\) they agree by `torusAction_scToTorus` and
  `conj_inl_mul`.

## Relation to the sources

Steinberg (Chapter 6, opening) lists the relations (A), (B), (B′) and (C)
satisfied in a Chevalley group. Chapter 7, Theorem 10 shows, for an
indecomposable root system and \(|k|>4\) (with \(|k|\ne 9\) in rank one),
that the group defined by (A) and (B), with (B′) used only in rank one, is a
universal central extension of the Chevalley group. For roots
\(\alpha,\beta\) in different components, \(\alpha+\beta\) is not a root and
the commutator relation (B) says that their root generators commute.
Matsumoto's Theorem 5.10 and Corollary 5.11
present the kernel over an infinite field by symbols. Brylinski–Deligne
(11.1.4)–(11.1.5) give the multiplication law
\(s(\alpha^\vee(a))s(\alpha^\vee(b))=s(\alpha^\vee(ab))\,\{a,b\}^{Q(\alpha^\vee)}\)
on the torus of each root \(\mathrm{SL}_2\), which is the value of `symbol` on
torus defects. Gan–Gao, §2.3–§2.5, describe the extension of a split simply
connected group attached to \(Q\), the elements \(s_\alpha(\alpha^\vee(a))\),
and the restriction diagram for the preimage torus; the lifts of `rootData`
are the images of the corresponding torus words.

In this module these inputs are hypotheses: the universality of
\(\mathrm{pr}\), the homomorphism \(\phi\) with its values on every torus
defect, and the injectivity of the torus-defect projection are the fields of
`FullKernelData`. No restriction on the field is imposed in the Lean
statements. Over the small fields excluded by the theorems above, the
hypotheses may fail and the construction does not apply.

## Sources

- Brylinski–Deligne, *Central extensions of reductive groups by \(K_2\)*,
  (11.1.4)–(11.1.5), printed p. 73 (PDF p. 69).
  `brylinski-deligne-2001-central-extensions`, SHA-256
  `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
- Gan–Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), §2.3–§2.5, printed pp. 197–199 (PDF
  pp. 215–217 of the retained file, which is the whole volume).
  `gan-gao-2018-langlands-weissman-program`, SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture
  Series 66 (2016), Chapter 6, opening, printed p. 43 (PDF p. 56), and
  Chapter 7, Theorem 10, printed pp. 49–50 (PDF pp. 62–63).
  `steinberg-2016-lectures-chevalley-groups`, SHA-256
  `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes
  semi-simples déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), §5,
  Théorème 5.10 and Corollaire 5.11, printed pp. 30–31 (PDF pp. 31–32).
  `matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
  `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
