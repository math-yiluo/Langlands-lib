# Compact-support base change for specified compactifications

Let `k` be a field of prime characteristic and let `ℓ` be a prime different from that
characteristic. In `Over (Spec k)` take a cartesian square

```
X' ──g'──▶ X
│          │
f'         f
│          │
▼          ▼
Y' ──g───▶ Y
```

whose objects have finite-type separated structure maps. For given compactifications `c` of
`f` and `c'` of `f'`, `compactSupportBaseChangeIso` compares compact-support pushforward
using `c` followed by pullback along `g` with pullback along `g'` followed by
compact-support pushforward using `c'`. The natural isomorphism is on arithmetic bounded
constructible complexes with coefficients `Profinite.padicAlgClRingObj ℓ`.

The compact-support base-change pasting in weil-conjectures gives an isomorphism for `c`
and its pullback compactification of `f'`. The proof then uses
`boundedConstructibleLowerShriekOfCompactificationIso_padicAlgCl` on `f'` to pass from
that compactification to `c'`.

This is the compact-support operation used in Laumon, *Transformation de Fourier,
constantes d'équations fonctionnelles et conjecture de Weil* (1987), (1.2.2.9),
printed p. 144, and in the related comparison (1.2.3.5), printed pp. 145–146.
Literature ID `laumon-1987-fourier-weil`, SHA-256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
