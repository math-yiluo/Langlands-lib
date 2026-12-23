# Hecke traces at a critical archimedean place

`CriticalSpectralStatement` is a conditional specialization of `FamilyTracesStatement` and `FamilyPlaceStatement` to the parameter and the archimedean enumeration of a `CriticalRow`. The spectral side here contains the simple data only. An added companion term would change the identity used for vanishing.

## Parameter and place

`E.linear assembled deg` is the linear parameter whose underlying global sum is `E.setting.seed`. Its degree is `E.setting.N` by `deg.seed` and `deg.global_eq`. The identification of the seed with the assembled sum gives self-duality over `E.setting.C`. The Hecke radius and class are the images of this very parameter under `D.t` and `D.c`.

Fix a lift of the seed with finite centre of its centralizer. Fix a simple datum `e`, an enumeration `τ` compatible with the infinite places in `places`, a resolution, and a finite cover of the fibres at these Hecke coordinates. Assume admissibility, symmetric transfer, lifting at `e` and the indicated spectral bounds. Given the preliminary results in the implication, one obtains surjectivity of the member map at `e`, a model `π` of the fibres and a tested index `j`. These choices precede the component forms and local expansions. The kernel test and subsequent assertions apply to `j` and, in the unitary case, to every index over the testing set.

## Spectral conclusion

At such an index one uses the same `X.terms hs ha` in the grouped spectral side and the local expansion. The hypotheses include genericity, the component identities, realization of the place, the spectrum and relative labels of its packet, finite scalars, rotations and the compatibility `KernelCoordinates`. The leading orbit probes must isolate the expansion for each admissible choice of packet expansions. The local basis must admit finite interpolation on the actual tests.

The left side on every family `Y` equals the sum of `J.traced` over the simple data. Some packet expansion satisfies `FamilyPlace.Ready` for this spectral side. If that sum on every `Y` equals a fixed complex multiple of the signed elliptic sum at the member of `Y`, **every simple fibre at the specified radius and class is empty**. This last implication presupposes the comparison identity. It neither supplies that identity nor asserts that the fibres are empty without it.

## Mathematical origin

This is a derived application of the grouping of simple data and the supplementary trace argument to the places of the restricted comparison. The sources for the grouping, place hypotheses and critical cases are as follows.

* J. Arthur, *The Endoscopic Classification of Representations*, §5.2, pp. 264 and 267, Assumption 5.4.1(c), p. 285, Lemmas 5.4.3–4, pp. 290–293 and §6.4, pp. 330–332, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §6.2, pp. 161–163, Assumption 6.4.1(c), p. 178, pp. 183–185 and §7.4, pp. 201–204, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
