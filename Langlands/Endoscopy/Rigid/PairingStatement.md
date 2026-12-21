# Statements: Proposition 5.3 and Corollary 5.4

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), Proposition 5.3 (printed
p. 597) and Corollary 5.4 (p. 598), with the errata (`kaletha-errata-addenda-2024`, §3,
SHA-256 `4ab0b4d4ab22871bf59c16fe16ba5698a5ef57165a5158098f024c3f065f08b7`) for Corollary 5.4.
Definitions are in `Langlands.Endoscopy.Rigid.Pairing`. This file states the results and does not
prove them.

- `YbarTorsionStatement` (Proposition 5.3): `Ȳ_{+,tor}(Z → G)` lies in the torsion of
  `π₁(Ḡ)/I π₁(G)`, i.e. embeds into `π₀(Z(Ĝ̄)⁺)^*`; it is all of the torsion when `G` is a torus and
  when `F` is a nonarchimedean local field of characteristic `0`; for `F ≅ ℝ` it consists of the
  torsion classes `m` with `ṡ(m̃) ṡ(σ m̃) = 1` for every character `ṡ` of `π₁(Ḡ)` (i.e. of `Z(Ĝ̄)`)
  and every lift `m̃`, where `σ` is complex conjugation: the characters killing the image of
  `N_{ℂ/ℝ}(ṡ) = ṡ · σ(ṡ)`.
- `PairingKernelStatement` (Corollary 5.4): for the canonical extension and families `ιT`, `ι` with
  the properties of Theorems 4.8 and 4.11, the pairing of `H¹_ab(u → W, Z → G)` with `Z(Ĝ̄)⁺` has
  trivial left kernel, and when `G` is a torus or `F` is `p`-adic every `ṡ` pairing trivially with
  all classes lies in the identity component (the pairing with `π₀(Z(Ĝ̄)⁺)` is perfect).

Corollary 5.4 also asserts functoriality in `[Z → G]`, which follows from the naturality of `ι`,
and that for `Z = 1` the pairing is Kottwitz's (Kottwitz, 1986, Theorem 1.2). The latter is not
stated in this file.
