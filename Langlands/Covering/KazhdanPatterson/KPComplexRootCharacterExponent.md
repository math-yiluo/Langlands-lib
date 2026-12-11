# The complex components of the root characters

Over a totally imaginary number field \(K\), let \(\omega\) be a quasicharacter of
`kpPowerCenterPreimage D c` and let \(\chi_{ij}\) be its root characters
(`IsKPRootPowerHeckeCharacter D c ω i j χ`): Hecke characters with
\(\chi_{ij}(x) = \omega(m^n [m, m']^{n(n-1)/2})\) for an element \(m\) over \(\alpha_{ij}^\vee(x)^n\).
At a complex place \(v\) write the component of \(\chi_{ij}\) as
`kpComplexCharacter d a`, \(z \mapsto (z/|z|)^d\,|z|_{\mathbb C}^{a}\) with \(|z|_{\mathbb C} = |z|^2\),
transported to the completion \(K_v\) by `kpComplexPlaceUnit` (the unit group isomorphism
induced by `InfinitePlace.Completion.ringEquivComplexOfIsComplex`). The module proves:

- `IsKPRootPowerHeckeCharacter.re_eq_of_infiniteComponent`: if \(\omega\) has real exponent \(l\)
  (`IsKPEisensteinExponent D c ω l`) and \(i \neq j\), then \(\operatorname{Re} a = n(l_i - l_j)\).
- `IsKPAdelicExceptionalCharacter.eq_of_infiniteComponent`: if \(\omega\) is exceptional
  (`IsKPAdelicExceptionalCharacter D c ω`) and \(j = i + 1\), then \(d = 0\) and \(a = 1\).
- `IsKPEisensteinExponent.re_sub_of_infiniteComponent`: if the components of \(\chi_{ij}\),
  \(i < j\), are \((z/|z|)^{n(k_{v,i} - k_{v,j})} |z|_{\mathbb C}^{n(s_{v,i} - s_{v,j})}\) (the
  hypothesis on `k` and `s` in `KPFiniteWhittakerContinuationProperties`), then
  \(\operatorname{Re}(s_{v,i} - s_{v,j}) = l_i - l_j\).
- `IsKPAdelicExceptionalCharacter.eq_of_infiniteComponents`: under the same hypothesis, at an
  exceptional \(\omega\), for \(i \le j\), \(k_{v,i} = k_{v,j}\) and
  \(n(s_{v,i} - s_{v,j}) = j - i\).

Auxiliary facts: `HeckeCharacter.infiniteComponent_eq_onIdeles` (the component at \(v\) is the
value on the idele with that component), `norm_kpComplexCharacter_eq_normSq_rpow`
(\(\|(z/|z|)^d |z|_{\mathbb C}^a\| = |z|_{\mathbb C}^{\operatorname{Re} a}\)),
`norm_kpComplexPlaceUnit` and `exists_kpComplexPlaceUnit`.

These are the facts about the archimedean parameters that Kazhdan and Patterson,
*Metaplectic forms* (Publ. Math. IHES 59, 1984), use in §II.2, pp. 121–122, for Corollary II.2.4:
the parameters \(s_v\) of the complex components have real parts fixed by the exponent of
\(\omega\), and at an exceptional character the simple root characters are the idele norm,
so all \(n(s_{v,i} - s_{v,j})\) are the integers \(j - i\) and the angular weights are equal.
They are derived from the definitions in the Library, not quoted statements.

## Proof

- Real part: evaluate at the unit \(z\) of \(K_v\) corresponding to \(2 \in \mathbb C^\times\).
  By `norm_kpComplexCharacter_eq_normSq_rpow` the norm of the component is \(4^{\operatorname{Re} a}\); by
  `IsKPRootPowerHeckeCharacter.norm_onIdeles` it is \(\|x\|^{n(l_i - l_j)}\) for the idele \(x\)
  with component \(z\), and that norm is \(|2|^2 = 4\) because the place is complex
  (`IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion`, `mult_eq_two`). Taking logarithms gives
  \(\operatorname{Re} a = n(l_i - l_j)\).
- Exceptional components: by `IsKPAdelicExceptionalCharacter.rootCharacter_eq` the simple root
  character is the idele norm, so \((w/|w|)^d |w|_{\mathbb C}^a = |w|^2\) for every
  \(w \in \mathbb C^\times\). If \(d \neq 0\), the unit \(w = e^{i\pi/d}\) has \(|w| = 1\) and
  \(w^d = -1\), which gives \(-1 = 1\). With \(d = 0\), \(e^{(a-1)t} = 1\) for every real \(t\) (take
  \(w = e^{t/2}\)). At \(t = 1\) this gives \(a - 1 = 2\pi i m\) for an integer \(m\); if
  \(m \neq 0\), then \(t = 1/(2m)\) gives \(e^{i\pi} = 1\), a contradiction. So \(a = 1\).
- `re_sub_of_infiniteComponent` is the real part statement with \(a = n(s_{v,i} - s_{v,j})\),
  divided by \(n \neq 0\).
- `eq_of_infiniteComponents` is proved by induction on \(j - i\): the case \(j = i\) is trivial;
  for the step from \(j - 1\) to \(j\), the simple root \((j-1, j)\) gives
  \(n(k_{v,j-1} - k_{v,j}) = 0\) and \(n(s_{v,j-1} - s_{v,j}) = 1\), and the differences add.
