# Based roots and coroots of the simply connected derived cover

Let \(p\) be a split pinning of a connected reductive group \(G\) over a
field \(k\). Let \(C\xrightarrow{\pi}D\xrightarrow{d}G\) be the simply
connected cover of the derived subgroup and its inclusion, as supplied
by `IsSimplyConnectedDerivedCover`. The definition
`SplitPinning.derivedCoverChoice` uses this cover and the torus \(T\) of
\(p\) as an `AlgebraicFundamentalGroup.Choice`. Its `scTorus` is the full
scheme-theoretic preimage \(T_{\mathrm{sc}} = C\times_G T\).

`SplitPinning.derivedCoverPinning` chooses a split pinning of \(C\) with
torus \(T_C\) and an isomorphism \(e:T_C\cong T_{\mathrm{sc}}\) over \(C\).
The constructor infers the affineness of \(C\) from the cover hypothesis.
In Lean, the same proof can be installed as a local instance when
using the standard `SplitPinning` projections on \(C\).
The field `DerivedCoverPinning.indexEquiv` matches the roots of \(C\)
with those of \(G\). Its restriction `DerivedCoverPinning.simpleEquiv`
matches the simple systems.

Write \(t:T_C\to T\) for \(e\) followed by the pullback projection
`scToTorus`. For a cover root \(\alpha_C\) with corresponding ambient root
\(\alpha\), `DerivedCoverPinning.root_eq` proves
\(\alpha\circ t=\alpha_C\), and `DerivedCoverPinning.coroot_eq` proves
\(t\circ\alpha_C^\vee=\alpha^\vee\). Both identities hold on the actual
character and cocharacter lattices over \(k\).

The proof applies `standardLeviDerivedPinning_with_face` to the zero
cocharacter. Its centralizer is \(G\), so the construction gives a split
pinning of \(D\) whose zero face contains every root of the original datum.
Perfectness of the lattice pairing identifies the face's coweight map
with pushforward along the torus inclusion. The proof lifts the torus of
\(D\) through \(\pi\) by `centralIsogenySplitMaximalTorusLift`. The two
torus squares give a map from the lift into \(T_{\mathrm{sc}}\). The preimage
is a torus closed in \(C\), so maximality of the lift makes that map an
isomorphism. The map on root data from `centralIsogenyRootDatumHom`
transports the base to the cover, and `RootPinning.ofSplitMaximalTorus`
chooses the simple-root Lie trivializations on that base. Composing the
comparison through the central isogeny with the zero-face comparison
gives the two lattice identities.

Milne, *Algebraic Groups* (2017), Definition 23.2 and Proposition 23.5,
gives the central-isogeny comparison of roots and coroots with exponent
one. Proposition 23.4 gives the transport of bases. These passages are
on printed pp. 484–486 (PDF pp. 500–502). Gan–Gao, *The
Langlands–Weissman program for Brylinski–Deligne extensions*, §2.5,
uses the based correspondence and the preimage square on printed
pp. 198–199 (PDF pp. 216–217).
