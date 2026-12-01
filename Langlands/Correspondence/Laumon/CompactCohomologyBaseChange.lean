import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.QuasiFiniteLowerShriekRanks
import Langlands.Correspondence.Laumon.StalkDimensionBaseChange
import Langlands.Correspondence.Laumon.FourierPullback
import WeilConjectures.WeilSheaf.PointTraceComparison
import WeilConjectures.WeilSheaf.BoundaryStrictHenselization
import WeilConjectures.AlgebraicGeometry.ResidueFieldFiniteEtale

/-!
# Compactly supported cohomology under a finite extension of the base field

Let `k ⊂ k₁` be finite fields, `ℓ` a prime different from their characteristic, `X` a separated
scheme of finite type over `k`, `X₁` a separated scheme of finite type over `k₁` and
`g : X₁ ⟶ X` a morphism making

```
X₁ ──g──▶ X
│         │
▼         ▼
Spec k₁ ─▶ Spec k
```

a cartesian square (for instance `X₁ = X ⊗_k k₁`). For a bounded constructible complex `K` on
`X` this module proves `dim H^n_c(X₁ ⊗ k̄₁, g^*K) = dim H^n_c(X ⊗ k̄, K)` for every `n`
(`compactCohomologyDimension_schemeUpperStar`), hence the equality of the compact-support Euler
characteristics (`compactEulerCharacteristic_schemeUpperStar`).

The proof pushes `K` forward to the point. Let `a : X ⟶ Spec k` and `a₁ : X₁ ⟶ Spec k₁` be the
structure morphisms and `c : Spec k₁ ⟶ Spec k`.

1. `dim H^n_c` does not change under `a_!` and `a₁_!`
   (`compactCohomologyDimension_lowerShriek`).
2. On the point `Spec k₀` of a finite field, `dim H^n_c` of a complex is the dimension of the
   geometric stalk of its `n`-th cohomology sheaf at the closed point
   (`finrank_compactlySupportedCohomology_spec`, `compactCohomologyDimension_fourierBase`).
3. Proper base change (`compactSupportBaseChangeIso`), applied to the square above regarded in
   schemes over `k`, gives `c^*(a_!K) ≅ a₁_!(g^*K)`. The lower shriek `a₁_!` over `k₁` is that of
   the compactification chosen by Nagata's theorem over `k₁`; it is the lower shriek over `k`
   attached to the same compactification, since both are built from the underlying morphisms of
   schemes.
4. The stalk dimensions at the closed points then agree by `stalkDimension_restrictBase` and
   `stalkDimension_upperStar`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Point

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

/-- On the point `Spec k₀`, the compactly supported cohomology `H^n_c` of a Weil complex `K` has
the dimension of the geometric stalk of `𝓗ⁿK` at the closed point. -/
theorem finrank_compactlySupportedCohomology_spec
    (K : WeilComplex k₀ l (Spec (CommRingCat.of k₀))) (n : ℤ)
    (z : (Spec (CommRingCat.of k₀)).finitePoints) :
    Module.finrank (PadicAlgCl l) (K.compactlySupportedCohomology n).carrier =
      Module.finrank (PadicAlgCl l) (((WeilComplex.homologySheaf n).obj K).stalk z).carrier := by
  let F := (WeilComplex.homologySheaf n).obj K
  let e := WeilComplex.derivedLowerShriekIdObjIso (k₀ := k₀) (l := l)
    (Spec (CommRingCat.of k₀)) K
  let s := (Spec (CommRingCat.of k₀) ↘ Spec (CommRingCat.of k₀)).geometricFiberPointOfFinitePoint z
  have : IsIso (Spec (CommRingCat.of k₀) ↘ Spec (CommRingCat.of k₀)) :=
    inferInstanceAs (IsIso (𝟙 _))
  have : IsIso
      (Spec (CommRingCat.of k₀) ↘ Spec (CommRingCat.of k₀)).geometricFiberToAlgebraicClosure :=
    pullback_snd_iso_of_left_iso _ _
  have : IsIso s := isIso_of_comp_hom_eq_id _
    (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricFiberToAlgebraicClosure _ z)
  exact (WeilSheaf.globalSectionsEquivOfIso
      ((WeilComplex.homologySheaf n).mapIso e)).toLinearEquiv.finrank_eq.trans
    (WeilCoefficients.linearEquivOfIso (asIso (F.globalSectionsToStalkObj s))).finrank_eq

end Point

section Base

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- On the point `fourierBase k = Spec k`, the dimension of `H^n_c` of a complex is its stalk
dimension at the closed point. -/
theorem compactCohomologyDimension_fourierBase
    (M : Dᵇc((fourierBase k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ)
    (z : (fourierBase k).left.finitePoints) :
    compactCohomologyDimension k ℓ (fourierBase k) M n = stalkDimension k ℓ (fourierBase k) M n z :=
  finrank_compactlySupportedCohomology_spec ((weilRealization k ℓ (fourierBase k)).obj M) n z

end Base

section BaseChange

variable (k : Type u) [Field k] [Fintype k] (k₁ : Type u) [Field k₁] [Fintype k₁] [Algebra k k₁]
  (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k₁ ≠ ℓ)]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  {X₁ : Over (Spec (.of k₁))} [LocallyOfFiniteType X₁.hom] [QuasiCompact X₁.hom]
  [IsSeparated X₁.hom]

/-- **Compactly supported cohomology under a finite extension of the base field.** For a
cartesian square `g : X₁ ⟶ X` over `Spec k₁ ⟶ Spec k`, with `X` and `X₁` separated of finite type
over `k` and `k₁`, and a bounded constructible complex `K` on `X`,
`dim H^n_c(X₁ ⊗ k̄₁, g^*K) = dim H^n_c(X ⊗ k̄, K)` for every `n`. -/
theorem compactCohomologyDimension_schemeUpperStar (g : X₁.left ⟶ X.left)
    (hg : IsPullback g X₁.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k k₁))))
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    compactCohomologyDimension k₁ ℓ X₁ ((schemeUpperStar ℓ g).obj K) n =
      compactCohomologyDimension k ℓ X K n := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : Module.Finite k k₁ := Module.Finite.of_finite
  let c := Spec.map (CommRingCat.ofHom (algebraMap k k₁))
  let a : X ⟶ fourierBase k := Over.homMk X.hom (Category.comp_id _)
  let a₁ : X₁ ⟶ fourierBase k₁ := Over.homMk X₁.hom (Category.comp_id _)
  have : IsSeparated a.left := inferInstanceAs (IsSeparated X.hom)
  have : LocallyOfFiniteType a.left := inferInstanceAs (LocallyOfFiniteType X.hom)
  have : QuasiCompact a.left := inferInstanceAs (QuasiCompact X.hom)
  have : IsSeparated a₁.left := inferInstanceAs (IsSeparated X₁.hom)
  have : LocallyOfFiniteType a₁.left := inferInstanceAs (LocallyOfFiniteType X₁.hom)
  have : QuasiCompact a₁.left := inferInstanceAs (QuasiCompact X₁.hom)
  let B₁' := restrictBase k k₁ (fourierBase k₁)
  let X₁' := restrictBase k k₁ X₁
  let gb : B₁' ⟶ fourierBase k := Over.homMk c (by simp [B₁', restrictBase, fourierBase, c])
  let a' : X₁' ⟶ B₁' := Over.homMk X₁.hom (by simp [X₁', B₁', restrictBase, fourierBase])
  let g' : X₁' ⟶ X := Over.homMk g hg.w
  have sq : IsPullback g' a' a gb :=
    IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext hg.w) hg
  let z : (fourierBase k).left.finitePoints := ⟨_, closedPoint_mem_finitePoints (K := k)⟩
  let z₁ : (fourierBase k₁).left.finitePoints := ⟨_, closedPoint_mem_finitePoints (K := k₁)⟩
  let e := (compactSupportBaseChangeIso ℓ sq (compactificationOverField a)
    (compactificationOverField a₁)).app K
  calc compactCohomologyDimension k₁ ℓ X₁ ((schemeUpperStar ℓ g).obj K) n
      = compactCohomologyDimension k₁ ℓ (fourierBase k₁)
          ((boundedConstructibleLowerShriek ℓ a₁).obj ((schemeUpperStar ℓ g).obj K)) n :=
        (compactCohomologyDimension_lowerShriek ℓ a₁ _ n).symm
    _ = stalkDimension k₁ ℓ (fourierBase k₁)
          ((boundedConstructibleLowerShriek ℓ a₁).obj ((schemeUpperStar ℓ g).obj K)) n z₁ :=
        compactCohomologyDimension_fourierBase k₁ ℓ _ n z₁
    _ = stalkDimension k ℓ B₁'
          ((boundedConstructibleLowerShriekOfCompactification ℓ (compactificationOverField a₁)
            (f := a')).obj ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
              g').obj K)) n z₁ :=
        (stalkDimension_restrictBase k k₁ (fourierBase k₁) ℓ _ n z₁).symm
    _ = stalkDimension k ℓ B₁' ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          gb).obj ((boundedConstructibleLowerShriek ℓ a).obj K)) n z₁ :=
        (stalkDimension_congr k ℓ B₁' e n z₁).symm
    _ = stalkDimension k ℓ (fourierBase k) ((boundedConstructibleLowerShriek ℓ a).obj K) n z :=
        stalkDimension_upperStar ℓ gb _ n z₁ z (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    _ = compactCohomologyDimension k ℓ (fourierBase k)
          ((boundedConstructibleLowerShriek ℓ a).obj K) n :=
        (compactCohomologyDimension_fourierBase k ℓ _ n z).symm
    _ = compactCohomologyDimension k ℓ X K n := compactCohomologyDimension_lowerShriek ℓ a K n

/-- **Compact-support Euler characteristics under a finite extension of the base field**
(`compactCohomologyDimension_schemeUpperStar`): `χ_c(X₁ ⊗ k̄₁, g^*K) = χ_c(X ⊗ k̄, K)`. -/
theorem compactEulerCharacteristic_schemeUpperStar (g : X₁.left ⟶ X.left)
    (hg : IsPullback g X₁.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k k₁))))
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    compactEulerCharacteristic k₁ ℓ X₁ ((schemeUpperStar ℓ g).obj K) =
      compactEulerCharacteristic k ℓ X K :=
  finsum_congr fun n ↦ by rw [compactCohomologyDimension_schemeUpperStar k k₁ ℓ g hg K n]

end BaseChange

end Langlands.Henniart.Laumon
