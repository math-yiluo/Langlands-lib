# Regular Hom and its right derived functors

Write $C$ for `Langlands.SmoothRep.{0,u,max u v} ℂ G`. The group is in
`Type u`. Taking the second universe parameter to be `max (u+1) v` gives
the carrier level used by the rational Aubert functor. The construction
uses neither a choice of parabolic nor a central character.

## The two actions

On $H=C_c^\infty(G,\mathbb C)$, `HarmonicAnalysis.SchwartzBruhat G`, take
`GroupAction.leftTests` and `GroupAction.rightTests`. These are the
commuting actions

$$
 (L_g h)(y)=h(g^{-1}y),\qquad (R_g h)(y)=h(yg).
$$

In particular $R_g$ is the action obtained from the right module law
$(h\cdot a)(y)=h(ya^{-1})$ by taking $a=g^{-1}$. This description uses
group translations and requires no Haar normalization. For the locally
compact Hausdorff totally disconnected groups below, smoothness on both
sides and the convolution formula for the left action are treated in
[RenardRegularHeckeProof](../Smooth/RenardRegularHeckeProof.md).

`regularHomAction X` acts by $f\mapsto R_g\circ f$ on the space of
intertwiners from $X$ to $(H,L)$. Commutation with $L$ keeps the result
in that space. `regularPrecomp` takes an arbitrary equivariant map to
pullback and commutes with this action. Together they give `regularHomRep`
on $C^{\mathrm{op}}$. `regularHom` takes the smooth part of this functor,
so a single open subgroup must fix the entire intertwiner. Additivity and
complex linearity follow by evaluating precomposition on a vector. This
part works over any topological group.

## Ambient projectives and cohomology

Suppose further that $G$ is Hausdorff, locally compact and totally
disconnected. `enoughProjectives` chooses a compact open $K$ and uses the
counit $\mathrm{c\text{-}Ind}_K^G(X|_K)\to X$. It is epic because restriction
is faithful, as one sees on vectors. All coefficients on $K$ have compact
support. Thus [projectivity for compact coefficients](../CompactCoefficient/AllProjectiveLifting.md)
applies to $X|_K$, and [compact induction](../Induction/OpenAdjunction.md)
preserves projectives because restriction preserves epimorphisms. The
presentation works for every $X$ in $C$. It need not be finitely generated.

`regularRHom` is Mathlib's `Functor.rightDerivedToHomotopyCategory` of
`regularHom`. An injective resolution in $C^{\mathrm{op}}$ resolves the
input projectively in $C$. Applying smooth regular Hom gives a cochain
complex in $C$ in degrees $0,1,\ldots$. The value of `regularExt G n` is
its degree $n$ cohomology by the definition of `Functor.rightDerived`.
Mathlib's `InjectiveResolution.isoRightDerivedToHomotopyCategoryObj` and
`InjectiveResolution.isoRightDerivedObj` identify these with computation
on any such resolution. Their `_hom_naturality` lemmas apply to each map
of resolutions lifting the input morphism. No projective objects in the
finite-length subcategory are needed.

## Origin and scope

Bernstein, *Representations of p-adic Groups*, notes by Rumelhart,
`bernstein-rumelhart-1992-representations`, SHA-256
`267ace245a9a6e994c78756d82afa1dfba6cdbcc74d79705abdd576fd90c6a86`,
IV §5.1, Definition 32 and the display defining $E^i$ on pp. 99–100,
uses all left intertwiners on finitely generated projectives. Taking
smooth vectors extends the formula to arbitrary projective terms.
Bernstein, Bezrukavnikov and Kazhdan, *Deligne-Lusztig duality and
wonderful compactification*, `bbk-1701-07329-deligne-lusztig-duality`,
SHA-256 `b4d7e169c2116d536827229d92c72e10d16697edf3477358bef10b32267562c6`,
Theorem 1.1, p. 2, specifies the regular bimodule and a separate split
central rank shift. The grading here is the unshifted Hom grading. This
module gives the ambient smooth construction. It does not establish
existence of a bounded resolution by finitely generated objects, removal
of smooth vectors on those terms, concentration or the Deligne–Lusztig
comparison.
