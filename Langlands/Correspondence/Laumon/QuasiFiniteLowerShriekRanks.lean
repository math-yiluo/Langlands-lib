import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.WeilRealizationOperations
import WeilConjectures.WeilSheaf.LowerShriekFunctoriality
import WeilConjectures.WeilSheaf.CohomologyShift
import WeilConjectures.DeligneLaumon.Reduction.FibreCohomology
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteStalk
import WeilConjectures.ZetaLinearAlgebra.FrobeniusModule.TraceSeries

/-!
# Stalk ranks and Euler characteristics under quasi-finite direct image with compact support

Let `f : Y ⟶ X` be a separated quasi-finite morphism of separated schemes of finite type over a
finite field `k`, and `K` a bounded constructible `ℓ`-adic complex on `Y`. This file proves

* `Langlands.Henniart.Laumon.degreeOver_mul_stalkRank_lowerShriek`: at a closed point `x` of `X`,
  `deg x · r_x(f_!K) = Σ_{y ↦ x} deg y · r_y(K)`, where `r_z` is the signed geometric stalk rank
  (`Langlands.Henniart.Laumon.stalkRank`) and `deg` the degree over `k`;
* `Langlands.Henniart.Laumon.compactCohomologyDimension_lowerShriek` and
  `Langlands.Henniart.Laumon.compactEulerCharacteristic_lowerShriek`:
  `dim H^n_c(X_k̄, f_!K) = dim H^n_c(Y_k̄, K)` for every `n`, hence `χ_c(X, f_!K) = χ_c(Y, K)`;

and packages the degree-weighted stalk-rank and compact-support Euler characteristic equalities as
`Langlands.Henniart.Laumon.QuasiFiniteLowerShriekRankStatement`, proved by
`Langlands.Henniart.Laumon.quasiFiniteLowerShriekRank`; the per-degree dimension equality stays a
separate result. For a finite morphism of proper curves and constructible torsion coefficients,
the proof of Raynaud, Séminaire Bourbaki 286, §4, Lemme 1 (printed pp. 133–134) compares ordinary
cohomology: a finite `f` has no higher direct images, so `χ(C, f_*A') = χ(C', A')`. The
degree-weighted stalk formula is the corresponding geometric-fibre computation over a finite
field. This file uses direct image with compact support throughout, which establishes both
identities for separated quasi-finite morphisms of finite type.

The stalk formula is proved on the Weil sheaves of the geometric fibres. For a Weil sheaf `F` on
`Y`, `AlgebraicGeometry.WeilSheaf.exists_charpolyRev_stalk_higherLowerShriek_zero` computes
`det(1 - T F_x | (f₀!F)_x̄)` as `∏_{y ↦ x} det(1 - T^{deg y / deg x} F_y | F_ȳ)`; taking degrees
(Frobenius is invertible, so `det(1 - T F | V)` has degree `dim V`) gives
`deg x · dim (f₀!F)_x̄ = Σ_{y ↦ x} deg y · dim F_ȳ`
(`AlgebraicGeometry.WeilSheaf.degreeOver_mul_finrank_stalk_higherLowerShriek_zero`). Since
`Rf₀!` is t-exact for quasi-finite `f`, `𝓗ⁱ(Rf₀!K) ≅ f₀!𝓗ⁱ(K)`, which gives the formula for each
cohomology sheaf and then for the alternating sums.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

/-- A `finsum` over the elements satisfying a predicate `P` is the sum over any finset whose
members are exactly those elements. -/
theorem finsum_prop_eq_finset_sum {α M : Type*} [AddCommMonoid M] {P : α → Prop} (s : Finset α)
    (hs : ∀ a, a ∈ s ↔ P a) (g : α → M) :
    ∑ᶠ (a : α) (_ : P a), g a = ∑ a ∈ s, g a := by
  rw [← finsum_mem_coe_finset]
  exact finsum_congr fun a ↦ finsum_congr_Prop (propext (hs a)).symm fun _ ↦ rfl

namespace AlgebraicGeometry

/-- A quasi-compact locally quasi-finite morphism has only finitely many points with finite
residue field over any point of its target. -/
theorem Scheme.Hom.finite_finitePoints_fibre {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] [QuasiCompact f] (y : Y) :
    {x : X.finitePoints | f.base x.1 = y}.Finite :=
  (f.finite_preimage_singleton y).preimage Subtype.val_injective.injOn

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

namespace WeilSheaf

variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))]

/-- The geometric stalks of a zero Weil sheaf are zero-dimensional. -/
theorem finrank_stalk_eq_zero_of_isZero {F : WeilSheaf k₀ l X} (hF : IsZero F)
    (x : X.finitePoints) : Module.finrank (PadicAlgCl l) (F.stalk x).carrier = 0 := by
  have : Subsingleton (F.stalk x).carrier :=
    ModuleCat.subsingleton_of_isZero ((WeilCoefficients.toModuleCat l).map_isZero
      ((Sheaf.Γ _ _).map_isZero ((_)^*[WeilCoefficients.{u} l].map_isZero
        ((ProEtale.AdicSheaf.forget _).map_isZero (isZero_iff_isZero_carrier.mp hF)))))
  exact Module.finrank_zero_of_subsingleton

/-- Isomorphic Weil sheaves have geometric stalks of the same dimension. -/
theorem finrank_stalk_congr {F G : WeilSheaf k₀ l X} (e : F ≅ G) (x : X.finitePoints) :
    Module.finrank (PadicAlgCl l) (F.stalk x).carrier =
      Module.finrank (PadicAlgCl l) (G.stalk x).carrier :=
  LinearEquiv.finrank_eq (WeilCoefficients.linearEquivOfIso
    ((Sheaf.Γ _ _).mapIso ((_)^*[_].mapIso ((ProEtale.AdicSheaf.forget _).mapIso
      ((Endofunctor.IsoAlgebra.forget _).mapIso ((ObjectProperty.ι _).mapIso e))))))

end WeilSheaf

section QuasiFinite

variable {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))]
  [Y.Over (Spec (CommRingCat.of k₀))] (f : X ⟶ Y) [f.IsOver (Spec (CommRingCat.of k₀))]

variable [IsSeparated f] [LocallyQuasiFinite f] [LocallyOfFiniteType f] [QuasiCompact f]
  [LocallyOfFiniteType (Y ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (Y ↘ Spec (CommRingCat.of k₀))]
  [QuasiSeparated (Y ↘ Spec (CommRingCat.of k₀))]

/-- **Stalk dimensions of a quasi-finite direct image.** For `f : X ⟶ Y` separated and
quasi-finite, a Weil sheaf `F` on `X` and a closed point `y` of `Y`,
`deg y · dim (f₀!F)_ȳ = Σ_{x ↦ y} deg x · dim F_x̄`, the sum running over the (finitely many)
closed points of `X` above `y`. -/
theorem WeilSheaf.degreeOver_mul_finrank_stalk_higherLowerShriek_zero (F : WeilSheaf k₀ l X)
    (y : Y.finitePoints) :
    ((Y ↘ Spec (CommRingCat.of k₀)).degreeOver y.1 : ℤ) *
        Module.finrank (PadicAlgCl l)
          (((WeilSheaf.higherLowerShriek k₀ l f 0).obj F).stalk y).carrier =
      ∑ᶠ (x : X.finitePoints) (_ : f.base x.1 = y.1),
        ((X ↘ Spec (CommRingCat.of k₀)).degreeOver x.1 : ℤ) *
          Module.finrank (PadicAlgCl l) (F.stalk x).carrier := by
  classical
  obtain ⟨s, hs, hpoly⟩ := WeilSheaf.exists_charpolyRev_stalk_higherLowerShriek_zero f F y
  set d := (Y ↘ Spec (CommRingCat.of k₀)).degreeOver y.1
  have hd : 0 < d := Nat.pos_of_ne_zero (Scheme.Hom.degreeOver_ne_zero _ y.2)
  have hdvd : ∀ x ∈ s, d ∣ (X ↘ Spec (CommRingCat.of k₀)).degreeOver x.1 := fun x hx ↦ by
    have := Scheme.Hom.degreeOver_dvd_of_isOver (k₀ := k₀) f x.2
    rwa [(hs x).1 hx] at this
  have hpos : ∀ x ∈ s, 0 < (X ↘ Spec (CommRingCat.of k₀)).degreeOver x.1 / d := fun x hx ↦
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Scheme.Hom.degreeOver_ne_zero _ x.2))
      (hdvd x hx)) hd
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_prod _ _ fun x hx ↦ (Polynomial.expand_ne_zero (hpos x hx)).2
    fun h ↦ by simpa [h] using LinearMap.coeff_zero_charpolyRev (F.stalk x).frobeniusEnd] at hdeg
  simp only [Polynomial.natDegree_expand] at hdeg
  change (((WeilSheaf.higherLowerShriek k₀ l f 0).obj F).stalk y).localPolynomial.natDegree =
    ∑ x ∈ s, (F.stalk x).localPolynomial.natDegree * _ at hdeg
  simp only [FrobeniusModule.natDegree_localPolynomial] at hdeg
  rw [finsum_prop_eq_finset_sum s hs]
  have : d * Module.finrank (PadicAlgCl l)
      (((WeilSheaf.higherLowerShriek k₀ l f 0).obj F).stalk y).carrier =
      ∑ x ∈ s, (X ↘ Spec (CommRingCat.of k₀)).degreeOver x.1 *
        Module.finrank (PadicAlgCl l) (F.stalk x).carrier := by
    rw [hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [mul_left_comm, Nat.mul_div_cancel' (hdvd x hx), mul_comm]
  exact_mod_cast this

/-- The direct image with compact support along a separated quasi-finite morphism is t-exact:
`Rf₀!` carries a Weil sheaf to a complex concentrated in degree zero. -/
theorem WeilSheaf.isZero_homologySheaf_derivedLowerShriek_of_ne_zero (G : WeilSheaf k₀ l X)
    {n : ℤ} (hn : n ≠ 0) :
    IsZero ((WeilComplex.homologySheaf n).obj
      ((WeilComplex.derivedLowerShriek k₀ l f).obj (WeilSheaf.toComplex.obj G))) := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · exact WeilSheaf.isZero_homologySheaf_derivedLowerShriek_of_neg G hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, (Int.toNat_of_nonneg hn.le).symm⟩
    exact isZero_higherLowerShriek_of_quasiFinite f m (by exact_mod_cast hn) G

/-- **Stalk dimensions of the cohomology sheaves of a quasi-finite direct image.** For
`f : X ⟶ Y` separated and quasi-finite, a Weil complex `K` on `X`, a closed point `y` of `Y` and
an integer `i`, `deg y · dim 𝓗ⁱ(Rf₀!K)_ȳ = Σ_{x ↦ y} deg x · dim 𝓗ⁱ(K)_x̄`. -/
theorem WeilComplex.degreeOver_mul_finrank_stalk_homologySheaf_derivedLowerShriek
    (K : WeilComplex k₀ l X) (i : ℤ) (y : Y.finitePoints) :
    ((Y ↘ Spec (CommRingCat.of k₀)).degreeOver y.1 : ℤ) *
        Module.finrank (PadicAlgCl l) (((WeilComplex.homologySheaf i).obj
          ((WeilComplex.derivedLowerShriek k₀ l f).obj K)).stalk y).carrier =
      ∑ᶠ (x : X.finitePoints) (_ : f.base x.1 = y.1),
        ((X ↘ Spec (CommRingCat.of k₀)).degreeOver x.1 : ℤ) *
          Module.finrank (PadicAlgCl l) (((WeilComplex.homologySheaf i).obj K).stalk x).carrier := by
  have : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀)) := by
    rw [← comp_over f (Spec (CommRingCat.of k₀))]; infer_instance
  obtain ⟨e⟩ := WeilComplex.nonempty_homologySheaf_map_iso (WeilComplex.derivedLowerShriek k₀ l f)
    (fun G _ hn ↦ WeilSheaf.isZero_homologySheaf_derivedLowerShriek_of_ne_zero f G hn) K i
  rw [WeilSheaf.finrank_stalk_congr e y]
  exact WeilSheaf.degreeOver_mul_finrank_stalk_higherLowerShriek_zero f _ y

/-- **Signed stalk ranks of a quasi-finite direct image.** For `f : X ⟶ Y` separated and
quasi-finite, a Weil complex `K` on `X` and a closed point `y` of `Y`,
`deg y · Σᵢ (-1)ⁱ dim 𝓗ⁱ(Rf₀!K)_ȳ = Σ_{x ↦ y} deg x · Σᵢ (-1)ⁱ dim 𝓗ⁱ(K)_x̄`. -/
theorem WeilComplex.degreeOver_mul_stalkEuler_derivedLowerShriek
    (K : WeilComplex k₀ l X) (y : Y.finitePoints) :
    ((Y ↘ Spec (CommRingCat.of k₀)).degreeOver y.1 : ℤ) *
        ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank (PadicAlgCl l)
          (((WeilComplex.homologySheaf i).obj
            ((WeilComplex.derivedLowerShriek k₀ l f).obj K)).stalk y).carrier : ℤ) =
      ∑ᶠ (x : X.finitePoints) (_ : f.base x.1 = y.1),
        ((X ↘ Spec (CommRingCat.of k₀)).degreeOver x.1 : ℤ) *
          ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank (PadicAlgCl l)
            (((WeilComplex.homologySheaf i).obj K).stalk x).carrier : ℤ) := by
  classical
  obtain ⟨S, hS⟩ := WeilComplex.exists_finset_isZero_homologySheaf K
  have hfin := Scheme.Hom.finite_finitePoints_fibre f y.1
  set s := hfin.toFinset
  have hs : ∀ x, x ∈ s ↔ f.base x.1 = y.1 := fun x ↦ hfin.mem_toFinset
  have hd : ((Y ↘ Spec (CommRingCat.of k₀)).degreeOver y.1 : ℤ) ≠ 0 := by
    exact_mod_cast Scheme.Hom.degreeOver_ne_zero _ y.2
  -- the complex-level identity, with the fibre sum over `s`
  have key := fun i ↦ (WeilComplex.degreeOver_mul_finrank_stalk_homologySheaf_derivedLowerShriek
    f K i y).trans (finsum_prop_eq_finset_sum s hs _)
  -- the stalks of `𝓗ⁱ K` vanish outside `S`, hence so do those of `𝓗ⁱ(Rf₀!K)`
  have h₁ : ∀ i ∉ S, ∀ x : X.finitePoints, Module.finrank (PadicAlgCl l)
      (((WeilComplex.homologySheaf i).obj K).stalk x).carrier = 0 := fun i hi x ↦
    WeilSheaf.finrank_stalk_eq_zero_of_isZero (hS i hi) x
  have h₂ : ∀ i ∉ S, Module.finrank (PadicAlgCl l) (((WeilComplex.homologySheaf i).obj
      ((WeilComplex.derivedLowerShriek k₀ l f).obj K)).stalk y).carrier = 0 := fun i hi ↦ by
    have := key i
    simp only [h₁ i hi, Nat.cast_zero, mul_zero, Finset.sum_const_zero, mul_eq_zero, hd,
      false_or, Nat.cast_eq_zero] at this
    exact this
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun i hi ↦ by
    by_contra h; exact hi (by simp [h₂ i h]), Finset.mul_sum, finsum_prop_eq_finset_sum s hs]
  have hR : ∀ x : X.finitePoints, ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank (PadicAlgCl l)
      (((WeilComplex.homologySheaf i).obj K).stalk x).carrier : ℤ) =
      ∑ i ∈ S, (i.negOnePow : ℤ) * (Module.finrank (PadicAlgCl l)
        (((WeilComplex.homologySheaf i).obj K).stalk x).carrier : ℤ) := fun x ↦
    finsum_eq_sum_of_support_subset _ fun i hi ↦ by
      by_contra h; exact (Function.mem_support.1 hi) (by simp [h₁ i h x])
  simp_rw [hR]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, key i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

end QuasiFinite

end AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- **Compactly supported cohomology under direct image with compact support.** For a
separated morphism `f : Y ⟶ X` of finite type between separated schemes of finite type over
`k`, `dim H^n_c(X_k̄, f_!K) = dim H^n_c(Y_k̄, K)` for every `n`: the Weil realization carries
`f_!` to `Rf₀!`, and `R(a_X)₀! ∘ Rf₀! ≅ R(a_Y)₀!` for the structure morphisms `a_X`, `a_Y`. -/
theorem compactCohomologyDimension_lowerShriek (f : Y ⟶ X) [IsSeparated f.left]
    [LocallyOfFiniteType f.left] [QuasiCompact f.left]
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    compactCohomologyDimension k ℓ X ((boundedConstructibleLowerShriek ℓ f).obj K) n =
      compactCohomologyDimension k ℓ Y K n := by
  let : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
  let : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType X.hom)
  let : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  let : IsSeparated (Y.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated Y.hom)
  let : LocallyOfFiniteType (Y.left ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType Y.hom)
  let : QuasiCompact (Y.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact Y.hom)
  let E₁ : (weilRealization k ℓ X).obj ((boundedConstructibleLowerShriek ℓ f).obj K) ≅
      (WeilComplex.derivedLowerShriek k ℓ f.left).obj ((weilRealization k ℓ Y).obj K) :=
    (weilRealizationLowerShriekIso ℓ f _).app K
  obtain ⟨e⟩ := WeilComplex.nonempty_derivedLowerShriek_comp_iso (k₀ := k) (l := ℓ) f.left
    (X.left ↘ Spec (.of k))
  let E₂ : (WeilComplex.derivedLowerShriek k ℓ (X.left ↘ Spec (.of k))).obj
        ((WeilComplex.derivedLowerShriek k ℓ f.left).obj ((weilRealization k ℓ Y).obj K)) ≅
      (WeilComplex.derivedLowerShriek k ℓ (Y.left ↘ Spec (.of k))).obj
        ((weilRealization k ℓ Y).obj K) :=
    (e.app _).symm ≪≫ (WeilComplex.derivedLowerShriekCongr (comp_over f.left _)).app _
  let E := (WeilComplex.compactlySupportedCohomologyEquivOfIso E₁ n).toLinearEquiv.trans
    (WeilSheaf.globalSectionsEquivOfIso ((WeilComplex.homologySheaf n).mapIso E₂)).toLinearEquiv
  exact E.finrank_eq

/-- **Compact-support Euler characteristics are invariant under direct image with compact
support**: `χ_c(X_k̄, f_!K) = χ_c(Y_k̄, K)`. -/
theorem compactEulerCharacteristic_lowerShriek (f : Y ⟶ X) [IsSeparated f.left]
    [LocallyOfFiniteType f.left] [QuasiCompact f.left]
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    compactEulerCharacteristic k ℓ X ((boundedConstructibleLowerShriek ℓ f).obj K) =
      compactEulerCharacteristic k ℓ Y K :=
  finsum_congr fun n ↦ by rw [compactCohomologyDimension_lowerShriek]

/-- **Degree-weighted stalk ranks under a quasi-finite direct image with compact support.**
For a separated quasi-finite morphism `f : Y ⟶ X` of separated schemes of finite type over `k`,
and a closed point `x` of `X` (a point with finite residue field),
`deg x · r_x(f_!K) = Σ_{y ↦ x} deg y · r_y(K)`, the sum running over the closed points of `Y`
above `x`. -/
theorem degreeOver_mul_stalkRank_lowerShriek (f : Y ⟶ X) [IsSeparated f.left]
    [LocallyQuasiFinite f.left] [LocallyOfFiniteType f.left] [QuasiCompact f.left]
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (x : X.left.finitePoints) :
    (X.hom.degreeOver x.1 : ℤ) * stalkRank k ℓ X ((boundedConstructibleLowerShriek ℓ f).obj K) x =
      ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x.1),
        (Y.hom.degreeOver y.1 : ℤ) * stalkRank k ℓ Y K y := by
  let : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType X.hom)
  let : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  let : QuasiSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiSeparated X.hom)
  let E₁ : (weilRealization k ℓ X).obj ((boundedConstructibleLowerShriek ℓ f).obj K) ≅
      (WeilComplex.derivedLowerShriek k ℓ f.left).obj ((weilRealization k ℓ Y).obj K) :=
    (weilRealizationLowerShriekIso ℓ f _).app K
  have h : stalkRank k ℓ X ((boundedConstructibleLowerShriek ℓ f).obj K) x =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank (PadicAlgCl ℓ)
        (((WeilComplex.homologySheaf i).obj ((WeilComplex.derivedLowerShriek k ℓ f.left).obj
          ((weilRealization k ℓ Y).obj K))).stalk x).carrier : ℤ) :=
    finsum_congr fun i ↦ by
      rw [stalkDimension, WeilSheaf.finrank_stalk_congr ((WeilComplex.homologySheaf i).mapIso E₁)]
  rw [h]
  exact WeilComplex.degreeOver_mul_stalkEuler_derivedLowerShriek f.left _ x

/-- **Stalk ranks and compact-support Euler characteristics under quasi-finite direct image with
compact support** (the compactly supported analogue of the Euler characteristic identity for
finite morphisms of proper curves in the proof of Raynaud, Séminaire Bourbaki 286, §4, Lemme 1,
printed pp. 133–134, together with the corresponding geometric-fibre computation of stalk ranks
over a finite field). Let `f : Y ⟶ X` be
a separated quasi-finite morphism of finite type between separated schemes of finite type over a
finite field `k`, `ℓ` a prime invertible in `k` and `K` a bounded constructible `ℓ`-adic complex
on `Y`. Then for every closed point `x` of `X`, `deg x · r_x(f_!K) = Σ_{y ↦ x} deg y · r_y(K)`,
the sum running over the closed points `y` of `Y` above `x`, where `deg` is the degree over `k`
and `r_z` the signed geometric stalk rank; and `χ_c(X_k̄, f_!K) = χ_c(Y_k̄, K)`. -/
def QuasiFiniteLowerShriekRankStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X Y : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (f : Y ⟶ X) [IsSeparated f.left] [LocallyQuasiFinite f.left] [LocallyOfFiniteType f.left]
    [QuasiCompact f.left] (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧),
    (∀ x : X.left.finitePoints,
      (X.hom.degreeOver x.1 : ℤ) *
          stalkRank k ℓ X ((boundedConstructibleLowerShriek ℓ f).obj K) x =
        ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x.1),
          (Y.hom.degreeOver y.1 : ℤ) * stalkRank k ℓ Y K y) ∧
    compactEulerCharacteristic k ℓ X ((boundedConstructibleLowerShriek ℓ f).obj K) =
      compactEulerCharacteristic k ℓ Y K

/-- Proof of `QuasiFiniteLowerShriekRankStatement`. -/
theorem quasiFiniteLowerShriekRank : QuasiFiniteLowerShriekRankStatement.{u} := by
  intro k _ _ ℓ _ _ X Y _ _ _ _ _ _ f _ _ _ _ K
  exact ⟨degreeOver_mul_stalkRank_lowerShriek ℓ f K, compactEulerCharacteristic_lowerShriek ℓ f K⟩

end Langlands.Henniart.Laumon
