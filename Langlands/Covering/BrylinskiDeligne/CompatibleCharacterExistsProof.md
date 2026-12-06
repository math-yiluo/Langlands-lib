# Compatible characters of T(𝒪) exist when Y/Y^sc is free

`Langlands.Covering.BrylinskiDeligne.LocalSplitCover.compatibleCharacterExists` proves
`Langlands.Covering.BrylinskiDeligne.LocalSplitCover.CompatibleCharacterExistsStatement.{u}`
of the module `Langlands.Covering.BrylinskiDeligne.LocalSplitCoverIntegral`.

The statement concerns a nonarchimedean local field \(F\) (`IsNonarchimedeanLocalField F`),
a witness `hζ` of a primitive \(n\)-th root of unity in \(F\), a split pinning `p` of a
group \(G\) with cocharacter lattice \(Y\) (`cocharacterLattice p.torus`) and coroot lattice
\(Y^{sc}\) (`CorootLattice p`), and a bisector datum \(\delta=(D,\eta)\) with
\(\eta : Y^{sc}\to F^\times\). If \(Y/Y^{sc}\) is a free \(\mathbb Z\)-module, it gives a
homomorphism \(\chi : T(\mathcal O)\to\mu_n(F)\) on `LocalTorusCover.integralPoints p.torus`
with `IsCompatibleCharacter hζ δ χ`, that is,
\[
\chi(\alpha^\vee(u)) = (\eta(\alpha^\vee),u)_n
\]
for every simple coroot \(\alpha^\vee\) and every \(u\in F^\times\) of order zero, where
\((\ ,\ )_n\) is `hilbertNormResidue hζ`. Nothing is assumed about \(n\) and the residue
characteristic: the field, \(n\), the group, the root system, the quadratic form and the
bisector datum are arbitrary.

## A retraction onto the coroot lattice

`exists_corootLatticeRetraction p hfree` gives a \(\mathbb Z\)-linear map
\(\mathrm{pr}:Y\to Y^{sc}\) with \(\mathrm{pr}(y)=y\) for \(y\in Y^{sc}\) (stated with
`corootLatticeInclusion p`). A free module is projective (`Module.Projective.of_free`), so
`Module.projective_lifting_property`, applied to the surjection
`(CorootLattice p).mkQ : Y → Y/Y^sc` and the identity of \(Y/Y^{sc}\), gives a section
\(s : Y/Y^{sc}\to Y\) of the quotient map \(q\). The element \(y-s(q(y))\) lies in the kernel
of \(q\), which is \(Y^{sc}\) (`Submodule.ker_mkQ`), and \(\mathrm{pr}\) is
\(y\mapsto y-s(q(y))\) with its codomain restricted to \(Y^{sc}\) (`LinearMap.codRestrict`).
For \(y\in Y^{sc}\) one has \(q(y)=0\), so \(\mathrm{pr}(y)=y\).

## A character of T(F)

Let \(\xi : Y\to F^\times\) be a homomorphism (written `Multiplicative Y →* Fˣ`).
The map \((a,y)\mapsto(\xi(y),a)_n\) on \(F^\times\times Y\) is biadditive, because the
Hilbert symbol `LocalTorusCover.hilbertPairing hζ` is a bimultiplicative pairing
\(F^\times\to F^\times\to\mu_n(F)\) (its values are `hilbertNormResidue hζ` by
`LocalTorusCover.hilbertPairing_apply`) and \(\xi\) is a homomorphism. It is balanced for the
integer scalars, since \((\xi(y),a^k)_n=(\xi(y),a)_n^k=(\xi(ky),a)_n\). `TensorProduct.liftAddHom`
therefore gives an additive map on \(F^\times\otimes Y\), the tensor product over
`ULift ℤ` used by `TorusSymbol.unitsTensorPointEquiv`. Composed with the inverse of that
equivalence \(F^\times\otimes Y\cong T(F)\) (the split torus structure is `p.isSplitTorus`
in the application), it gives the character `unitLatticeCharacter hζ ξ hT` of the rational
points \(T(F)\). The lemma `unitLatticeCharacter_cocharacterPoint` evaluates it on
cocharacter points: \(y(a)\mapsto(\xi(y),a)_n\), because `unitsTensorPointEquiv` sends
\(a\otimes y\) to `TorusSymbol.cocharacterPoint y a` (`TorusSymbol.unitsTensorPointEquiv_tmul`).

## The compatible character

`exists_integralCharacter hζ δ hfree` takes \(\mathrm{pr}\) from the first step and
\(\xi=\eta\circ\mathrm{pr}\), and lets \(\chi\) be the restriction of
`unitLatticeCharacter hζ ξ p.isSplitTorus` to the subgroup
`LocalTorusCover.integralPoints p.torus`. For a simple coroot indexed by
\(j\in\) `p.base.support` and \(u\) of order zero,
\[
\chi(\alpha_j^\vee(u)) = (\eta(\mathrm{pr}(\alpha_j^\vee)),u)_n = (\eta(\alpha_j^\vee),u)_n ,
\]
where \(\alpha_j^\vee\) is `p.rootDatum.coroot j`, which equals
`corootLatticeInclusion p (simpleCorootBasis p j)` by
`corootLatticeInclusion_simpleCorootBasis`, and \(\mathrm{pr}\) fixes it. This is the
defining condition of `IsCompatibleCharacter hζ δ χ`, and `compatibleCharacterExists`
introduces the binders of the statement and applies `exists_integralCharacter`.

The character constructed is defined on all of \(T(F)\); its values on \(T(\mathcal O)\)
off the simple coroots depend on the chosen retraction, and the proof uses no property of the
order of \(u\) beyond the membership of \(\alpha^\vee(u)\) in \(T(\mathcal O)\)
(`LocalTorusCover.cocharacterPoint_mem_integralPoints`).

## Source

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
Astérisque 398 (2018), §4 (the tame case), printed pp. 207–212. In §4.3 (printed p. 208),
the residual extension splits exactly when its cocharacter splitting \(f_\kappa\) over
\(Y^{sc}\) extends to \(Y\). Freeness of \(Y/Y^{sc}\) suffices. The construction above uses
this lattice extension argument to extend \(\eta\) along the retraction \(\mathrm{pr}\)
and construct a compatible character of \(T(\mathcal O)\).

Let \(\kappa\) be the residue field, \(q=\#\kappa\), and
\(m=\operatorname{ord}(\eta(\alpha^\vee))\). At degree \(n=q-1\), the tame symbol of
§4.1 (printed p. 207) gives the central residue coordinate \(\bar t^{-m}\) for the
simple-coroot section on integral units \(t\) in step (e) of the proof of Proposition 4.1
(printed p. 210). The Library's arithmetic formula `hilbertNormResidue_tame` applies
`tameResiduePower` to the inverse tame symbol. At degree \(q-1\),
`rootsOfUnityReduction_tameResiduePower` thus identifies the reduction of the arithmetic
coefficient \((\eta(\alpha^\vee),t)_{q-1}\) with \(\bar t^m\), the inverse of the
paper's central residue coordinate.

Theorem 4.2 (printed p. 211) gives the splitting of the residual extension and of the
cover over \(K\) at degree \(q-1\) when \(Y/Y^{sc}\) is free. The following paragraph
obtains the splitting at other tame degrees by pushout.

Literature ID `gan-gao-2018-langlands-weissman-program`. The corresponding one-based pages
of the retained PDF are 225–230. Section 4.1 is on PDF p. 225, §4.3 on p. 226,
Proposition 4.1 on pp. 227–228, and Theorem 4.2 and the following paragraph on p. 229.
The SHA-256 is
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
