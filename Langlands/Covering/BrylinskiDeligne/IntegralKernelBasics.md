# Kernel elements of the full Steinberg group in the `n`-fold cover

The module `Langlands.Covering.BrylinskiDeligne.IntegralKernelBasics` (namespace
`LocalSplitCover.IntegralKernel`) fixes the notation used by the proof of
`LocalSplitCover.IntegralRootSplittingStatement` and proves the uniqueness principle on which
all comparisons between the cover and the matrices rest.

## Setting and notation

`F` is a nonarchimedean local field with a primitive `n`-th root of unity
(`hζ : (primitiveRoots n F).Nonempty`), `S : SteinbergTorusCover q M δ E` a cover of `G(F)`
presented through the full Steinberg group `St` of the simply connected derived cover `C`.

* `lift hζ S : St →* Cover hζ S` is `SplitK2CoverPushout.steinbergLift S` for the Hilbert symbol
  `hilbertNormResidueSteinbergSymbol hζ` (the map `λ` to the `n`-fold cover);
* `proj q M : St →* C(F)` is `pinnedFullSteinbergProjection q.pinning M` (the map `π`);
* `gen α t` is the root generator `x_α(t)` of `St`.

## Results

* `gen_add`, `gen_zero`, `gen_neg`: `x_α` is additive (relation (A) of the full Steinberg
  group).
* `natCast_ne_zero`: `(n : F) ≠ 0`, since `F` contains a primitive `n`-th root of unity.
* `rightHom_lift`: `λ` lies over `G(F)` through `π` and the map `C(F) → G(F)`.
* `lift_mem_range_inl`, `commute_lift`, `lift_pow_eq_one`: if `π w = 1`, then `λ w` lies in the
  image of `μₙ(F)`, hence is central and has `n`-th power `1`.
* `lift_conj_eq_of_proj` (**uniqueness of lifts**): if `π(g x_β(t) g⁻¹) = π(x_β'(c t))` for
  every `t`, then `λ(g x_β(t) g⁻¹) = λ(x_β'(c t))` for every `t`.

## Proof of the uniqueness principle

Put `d(t) = g x_β(t) g⁻¹ x_β'(c t)⁻¹`. By hypothesis `π(d(t)) = 1`, so `λ(d(t))` is central of
exponent dividing `n`. Using the additivity of `x_β` and `x_β'` and the centrality,
`λ(d(s + t)) = λ(d(s)) λ(d(t))`, hence `λ(d(m s)) = λ(d(s))^m` for natural `m`. Writing
`t = n · (t / n)` gives `λ(d(t)) = λ(d(t/n))^n = 1`.

## Sources

* H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*, Ann.
  Sci. École Norm. Sup. (4) 2 (1969), §12, printed p. 58 (PDF p. 59): the lifts `x̃_α(u)` in the
  universal cover and the kernel `μ` of the cover.
* R. Steinberg, *Lectures on Chevalley groups*, AMS University Lecture Series 66 (2016),
  Chapter 6, Lemma 37, printed p. 44 (PDF p. 57), where conjugation formulas are lifted from the
  Chevalley group to the Steinberg group by a uniqueness argument (via Lemma 36, printed p. 43).
