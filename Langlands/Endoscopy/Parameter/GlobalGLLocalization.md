# Localization of formal global GL sums

`Langlands.Endoscopy.Parameter.GlobalGL.localization` proves
[`LocalizationStatement`](GlobalGLStatement.md#localizationstatement) for the
[formal parameters](GlobalGL.md). The argument applies to both local kinds.
The component maps are supplied, and each duality conclusion assumes the
corresponding `Compatible` relation on cuspidal labels.

## Degrees and multiplicities

Write $b=(m,\mu,n)$ and $b^*=(m,\mu^*,n)$. The involution on the labels of
rank $m$ gives `dualBlock_involutive`. Composing the two multiset maps then
proves $(s^*)^*=s$ in `dual_dual`. Both $b^*$ and the localized block
$f(b)=(m,f_m(\mu),n)$ have degree $mn$. Composing each block map with
`Block.degree` therefore gives the original degree function. Summing over
all occurrences proves `degree_dual` and `degree_localize`.

The involution on blocks is injective. By `Multiset.count_map_eq_count'`
applied at $b^*$, the count of $(b^*)^*=b$ in $s^*$ equals that of $b^*$ in
$s$. This is `multiplicity_dual`. Multiset equality is equality of all counts,
so `selfDual_iff_multiplicity` gives

$$s^*=s \quad\Longleftrightarrow\quad
  \forall b,\ \operatorname{mult}_s(b^*)=\operatorname{mult}_s(b).$$

Localization can send distinct blocks to the same local block $c$. The
companion lemma `multiplicity_localize` uses `Multiset.count_map` to count
the occurrences in $s$ satisfying $f(b)=c$. Thus two distinct labels of
the same rank with the same local image and Arthur dimension contribute
twice if each occurs once.

## Matching local blocks

Write $f(s)$ for `localize f s`. Given `Compatible D f g`, the lemma
`Compatible.dualSums` matches $f(s)$ with $g(s^*)$. After composing the
maps on the right, `Multiset.rel_map` reduces the desired `DualSums` to a
relation between two copies of $s$. By `Multiset.rel_refl_of_refl_on` it
suffices to pair each occurrence of $b$ with itself. Its images $f(b)$ and
$g(b^*)$ have the same $m,n$, and compatibility at $m,\mu$ supplies the
`DualClasses` witness required by `DualBlocks`.

Taking $g=f$ gives the nonsplit conclusion. At a split place put
$p=(f(s),g(s))$ and $q=(f(s^*),g(s^*))$ in the order $w,\bar w$. With
`ConjugationData.untwisted W`, compatibility from $g$ to $f$ pairs $p_2$
with $q_1$, and compatibility from $f$ to $g$ pairs $p_1$ with $q_2$.
Each component has the full degree of $s$. For $s^*=s$ this gives ordinary
duality between opposite components.

The formal argument comes from C. P. Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv:1206.0882v5,
`mok-1206-0882-v5`, SHA-256
`48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`,
§2.3, (2.3.2)–(2.3.3) on p. 16, the multiplicity criterion on p. 17 and
the localization paragraphs on pp. 18–19. The proof works entirely with
formal sums and leaves the local Langlands correspondence and its duality
compatibilities as inputs.
