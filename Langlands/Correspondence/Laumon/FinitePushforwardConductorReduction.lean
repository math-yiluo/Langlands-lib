import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.QuasiFiniteLowerShriekRanks
import Langlands.AlgebraicGeometry.CurveFundamentalIdentity
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseNilInvariance

/-!
# Reduction of the finite-pushforward conductor formulas

`Langlands.Henniart.Laumon.FinitePushforwardConductorStatement` collects, for a finite morphism
`f : Y → X` of smooth integral curves over a finite field with separable extension of function
fields of degree `n`, the generic rank, stalk rank, Swan, total conductor and compact-support
Euler characteristic identities for `f_* = f_!`, and the constant-coefficient Riemann–Hurwitz
formula. This file reduces it to three inputs: `LocalTermsStatement`, the Swan clause
`FinitePushforwardSwanStatement` and the Riemann–Hurwitz clause
`FinitePushforwardRiemannHurwitzStatement`
(`FinitePushforwardConductorReductionStatement`, proved by
`finitePushforwardConductorReduction`).

## Main results

* `Scheme.Hom.eq_genericPoint_of_apply_eq`: for a finite morphism of integral schemes, only the
  generic point lies over the generic point.
* `exists_finitePoints_mem`: a nonempty open of a scheme locally of finite type over a finite
  field contains a point with finite residue field.
* `exists_opens_forall_isAdicLisseSheaf`: under `LocalTermsStatement`, all cohomology sheaves of
  a constructible complex on a smooth curve are lisse on one open containing the generic point.
* `finsum_fibre_eq_sum`, `finsum_finitePoints_fibre_eq_sum`: sums over a fibre of `f` above a
  closed point as sums over the finset `fibreFinset f x`.
* `sum_fibreFinset_ramificationIndex_mul_degreeOver`: the fundamental identity
  `Σ_{y ↦ x} e_y deg y = n deg x` as a finset sum.
* `genericRank_lowerShriek`: under `LocalTermsStatement`, `r(f_!K) = n r(K)`.
* `degreeOver_mul_totalConductor_lowerShriek`: the total conductor formula from the generic rank
  and Swan formulas.
* `FinitePushforwardSwanStatement`, `FinitePushforwardRiemannHurwitzStatement`: the Swan and
  Riemann–Hurwitz clauses of the target as separate statements.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Points

/-- For a finite morphism `f : Y ⟶ X` of integral schemes, the generic point of `Y` is the only
point of `Y` over the generic point of `X`. -/
theorem Scheme.Hom.eq_genericPoint_of_apply_eq {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsFinite f] {y : Y} (hy : f y = genericPoint X) : y = genericPoint Y := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hηW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  replace hW : IsAffineOpen W := hW
  have hU : IsAffineOpen (f ⁻¹ᵁ W) := hW.preimage f
  have hyU : y ∈ f ⁻¹ᵁ W := show f y ∈ W from hy ▸ hηW
  have : Nonempty W := ⟨⟨_, hηW⟩⟩
  have : Nonempty (f ⁻¹ᵁ W) := ⟨⟨_, hyU⟩⟩
  have hηU : genericPoint Y ∈ f ⁻¹ᵁ W :=
    ((genericPoint_spec Y).mem_open_set_iff (f ⁻¹ᵁ W).2).mpr ⟨y, trivial, hyU⟩
  let φ : Γ(X, W) ⟶ Γ(Y, f ⁻¹ᵁ W) := f.appLE W (f ⁻¹ᵁ W) le_rfl
  let : Algebra Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := φ.hom.toAlgebra
  have : Module.Finite Γ(X, W) Γ(Y, f ⁻¹ᵁ W) := by
    have := f.finite_app W hW
    rwa [← Scheme.Hom.appLE_eq_app] at this
  have hc := IsAffineOpen.comap_primeIdealOf_appLE W hW (f ⁻¹ᵁ W) hU le_rfl hyU
  have hfy : hW.primeIdealOf ⟨f y, hyU⟩ = ⊥ := by
    have : (⟨f y, hyU⟩ : W) = ⟨genericPoint X, hηW⟩ := Subtype.ext hy
    rw [this, hW.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
  have hq : hU.primeIdealOf ⟨y, hyU⟩ = ⊥ := by
    refine PrimeSpectrum.ext (Ideal.eq_bot_of_under_eq_bot (R := Γ(X, W)) ?_)
    have := congrArg PrimeSpectrum.asIdeal (hc.trans hfy)
    exact this
  have hη : hU.primeIdealOf ⟨genericPoint Y, hηU⟩ = ⊥ := by
    rw [hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
  calc y = hU.fromSpec (hU.primeIdealOf ⟨y, hyU⟩) := (hU.fromSpec_primeIdealOf ⟨y, hyU⟩).symm
    _ = hU.fromSpec (hU.primeIdealOf ⟨genericPoint Y, hηU⟩) := by rw [hq, hη]
    _ = genericPoint Y := hU.fromSpec_primeIdealOf ⟨genericPoint Y, hηU⟩

/-- A nonempty open of a scheme locally of finite type over a finite field contains a point with
finite residue field. -/
theorem exists_finitePoints_mem {k : Type u} [Field k] [Finite k] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] (O : X.left.Opens) (hO : (O : Set X.left).Nonempty) :
    ∃ x : X.left.finitePoints, x.1 ∈ O := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x, hxO, hxc⟩ :=
    (dense_iff_closure_eq.mpr closure_closedPoints).inter_open_nonempty (O : Set X.left) O.2 hO
  rw [← X.hom.finitePoints_eq_closedPoints] at hxc
  exact ⟨⟨x, hxc⟩, hxO⟩

end Points

section Lisse

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- A common lisse open: under `LocalTermsStatement`, for a constructible complex `K` on a smooth
curve over a finite field there is an open containing the generic point on which every
cohomology sheaf of `K` is lisse. -/
theorem exists_opens_forall_isAdicLisseSheaf (hLT : LocalTermsStatement.{u}) {k : Type u}
    [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left] (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    ∃ U : X.left.Opens, genericPoint X.left ∈ U ∧ ∀ i : ℤ,
      ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) := by
  classical
  have hlisse := ((hLT k ℓ X).2.1 K).2.2.2.2.1
  choose U hUne hUl using hlisse
  obtain ⟨a, b, hab⟩ := ((ProEtale.mem_boundedConstructible_iff _ K.obj).1 K.property).1
  have hη : ∀ i, genericPoint X.left ∈ U i := fun i ↦ by
    obtain ⟨⟨z, hz⟩⟩ := hUne i
    exact ((genericPoint_spec X.left).mem_open_set_iff (U i).2).mpr ⟨z, trivial, hz⟩
  let V : X.left.Opens := ⟨⋂ i ∈ Finset.Icc a b, (U i : Set X.left),
    isOpen_biInter_finset fun i _ ↦ (U i).2⟩
  refine ⟨V, Set.mem_iInter₂.mpr fun i _ ↦ hη i, fun i ↦ ?_⟩
  by_cases hi : i ∈ Finset.Icc a b
  · have hle : V ≤ U i := fun z hz ↦ Set.mem_iInter₂.mp hz i hi
    exact ProEtale.IsAdicLisseSheaf.upperStar_of_comp (Scheme.homOfLE_ι _ hle) (hUl i)
  · refine ProEtale.IsAdicLisseSheaf.of_isZero ?_
    have h0 : IsZero ((DerivedCategory.homologyFunctor _ i).obj K.obj) := hab i (by
      rw [Finset.mem_Icc] at hi
      omega)
    exact Functor.map_isZero _ (Functor.map_isZero _ h0)

end Lisse

section Fibre

variable {k : Type u} [Field k] [Finite k] {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] (f : Y ⟶ X) [IsFinite f.left]

/-- The finset of points with finite residue field of `Y` over a point `x` of `X`. -/
abbrev fibreFinset (x : X.left) : Finset Y.left.finitePoints :=
  (AlgebraicGeometry.Scheme.Hom.finite_finitePoints_fibre f.left x).toFinset

omit [Finite k] [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] in
/-- A point lies in `fibreFinset f x` exactly when it maps to `x`. -/
theorem mem_fibreFinset {x : X.left} (y : Y.left.finitePoints) :
    y ∈ fibreFinset f x ↔ f.left y.1 = x := by
  simp [fibreFinset]

/-- Over a point `x` of `X` with finite residue field, every point of `Y` has finite residue
field, so a `finsum` over the fibre is a sum over `fibreFinset f x`. -/
theorem finsum_fibre_eq_sum {M : Type*} [AddCommMonoid M] (x : X.left.finitePoints)
    (g : Y.left → M) :
    ∑ᶠ (y : Y.left) (_ : f.left y = x.1), g y = ∑ y ∈ fibreFinset f x.1, g y.1 := by
  classical
  have hx : IsClosed {x.1} := (Set.ext_iff.mp X.hom.finitePoints_eq_closedPoints x.1).mp x.2
  have hmem : ∀ y : Y.left, f.left y = x.1 → y ∈ Y.left.finitePoints := fun y hy ↦ by
    rw [Y.hom.finitePoints_eq_closedPoints]
    exact f.left.isClosed_singleton_of_apply (hy ▸ hx)
  rw [finsum_prop_eq_finset_sum ((fibreFinset f x.1).map (Function.Embedding.subtype _)) ?_ g,
    Finset.sum_map]
  · rfl
  · intro y
    simp only [Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_fibreFinset f z).1 hz
    · intro hy
      exact ⟨⟨y, hmem y hy⟩, (mem_fibreFinset f _).2 hy, rfl⟩

omit [Finite k] [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] in
/-- A `finsum` over the points with finite residue field over `x` is a sum over
`fibreFinset f x`. -/
theorem finsum_finitePoints_fibre_eq_sum {M : Type*} [AddCommMonoid M] (x : X.left)
    (g : Y.left.finitePoints → M) :
    ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x), g y = ∑ y ∈ fibreFinset f x, g y :=
  finsum_prop_eq_finset_sum _ (fun y ↦ mem_fibreFinset f y) g

end Fibre

section GenericRank

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
  [QuasiCompact X.hom] [IsIntegral X.left]
  [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
  [QuasiCompact Y.hom] [IsIntegral Y.left]

omit [IsSeparated X.hom] [QuasiCompact X.hom] [IsSeparated Y.hom] in
/-- **The fundamental identity at a point with finite residue field**, as a sum over
`fibreFinset f x`. -/
theorem sum_fibreFinset_ramificationIndex_mul_degreeOver (f : Y ⟶ X) [IsFinite f.left]
    (hgen : f.left (genericPoint Y.left) = genericPoint X.left) (x : X.left.finitePoints) :
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    ∑ y ∈ fibreFinset f x.1, f.left.ramificationIndex y.1 * (Y.hom.degreeOver y.1 : ℤ) =
      Module.finrank X.left.functionField Y.left.functionField * (X.hom.degreeOver x.1 : ℤ) := by
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) :=
    ‹SmoothOfRelativeDimension 1 X.hom›
  have : SmoothOfRelativeDimension 1 (Y.left ↘ Spec (.of k)) :=
    ‹SmoothOfRelativeDimension 1 Y.hom›
  have hx : IsClosed {x.1} := (Set.ext_iff.mp X.hom.finitePoints_eq_closedPoints x.1).mp x.2
  rw [← finsum_fibre_eq_sum f x (fun y ↦ f.left.ramificationIndex y * (Y.hom.degreeOver y : ℤ))]
  exact Langlands.AlgebraicGeometry.curveFundamentalIdentity k X.left Y.left f.left hgen x.1 hx

/-- **The generic rank of a finite direct image** (Raynaud 1965, §4, proof of Lemme 1, p. 134:
`cl_R(A_η̄) = [K' : K] cl_R(A'_η̄')` for `A = f_*A'`). Assume `LocalTermsStatement`. For a finite morphism `f : Y ⟶ X` of smooth integral curves over a
finite field with separable extension of function fields of degree `n`, `r(f_!K) = n r(K)`. -/
theorem genericRank_lowerShriek (hLT : LocalTermsStatement.{u}) (f : Y ⟶ X) [IsFinite f.left]
    (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (hsep : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField)
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    genericRank ℓ X.left ((boundedConstructibleLowerShriek ℓ f).obj K) =
      (Module.finrank X.left.functionField Y.left.functionField : ℤ) * genericRank ℓ Y.left K := by
  classical
  let := (f.left.functionFieldMap hgen).hom.toAlgebra
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of k)) :=
    ‹SmoothOfRelativeDimension 1 X.hom›
  have : SmoothOfRelativeDimension 1 (Y.left ↘ Spec (.of k)) :=
    ‹SmoothOfRelativeDimension 1 Y.hom›
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  set L := (boundedConstructibleLowerShriek ℓ f).obj K
  obtain ⟨UX, hηX, hUX⟩ := exists_opens_forall_isAdicLisseSheaf ℓ hLT X L
  obtain ⟨UY, hηY, hUY⟩ := exists_opens_forall_isAdicLisseSheaf ℓ hLT Y K
  obtain ⟨V, hηV, hV⟩ :=
    Langlands.AlgebraicGeometry.Scheme.Hom.exists_opens_ramificationIndex_eq_one (k := k)
      f.left hgen hsep
  have hcl : IsClosed (f.left '' (UY : Set Y.left)ᶜ) :=
    f.left.isClosedMap _ UY.2.isClosed_compl
  have hηF : genericPoint X.left ∉ f.left '' (UY : Set Y.left)ᶜ := by
    rintro ⟨y, hy, hfy⟩
    exact hy ((Scheme.Hom.eq_genericPoint_of_apply_eq f.left hfy) ▸ hηY)
  let O : X.left.Opens := UX ⊓ V ⊓ ⟨_, hcl.isOpen_compl⟩
  obtain ⟨x, hxO⟩ := exists_finitePoints_mem X O ⟨genericPoint X.left, ⟨⟨hηX, hηV⟩, hηF⟩⟩
  have : Nonempty UX := ⟨⟨_, hηX⟩⟩
  have : Nonempty UY := ⟨⟨_, hηY⟩⟩
  have hrX : stalkRank k ℓ X L x = genericRank ℓ X.left L :=
    (((hLT k ℓ X).2.1 L).2.2.2.2.2.2.1 UX hUX x hxO.1.1).1
  have hxc : IsClosed {x.1} := (Set.ext_iff.mp X.hom.finitePoints_eq_closedPoints x.1).mp x.2
  have hrY : ∀ y : Y.left.finitePoints, f.left y.1 = x.1 →
      stalkRank k ℓ Y K y = genericRank ℓ Y.left K := fun y hy ↦
    (((hLT k ℓ Y).2.1 K).2.2.2.2.2.2.1 UY hUY y (by
      by_contra h
      exact hxO.2 ⟨y.1, h, hy⟩)).1
  have he : ∀ y : Y.left, f.left y = x.1 → f.left.ramificationIndex y = 1 := fun y hy ↦
    hV y (hy ▸ hxO.1.2) (f.left.isClosed_singleton_of_apply (hy ▸ hxc))
  have hfund := sum_fibreFinset_ramificationIndex_mul_degreeOver f hgen x
  have hdeg := degreeOver_mul_stalkRank_lowerShriek ℓ f K x
  rw [hrX, finsum_finitePoints_fibre_eq_sum f x.1] at hdeg
  rw [Finset.sum_congr rfl fun y hy ↦ by
    rw [hrY y ((mem_fibreFinset f y).1 hy)], ← Finset.sum_mul] at hdeg
  rw [Finset.sum_congr rfl fun y hy ↦ by
    rw [he y.1 ((mem_fibreFinset f y).1 hy), one_mul]] at hfund
  rw [hfund] at hdeg
  have hx0 : (X.hom.degreeOver x.1 : ℤ) ≠ 0 := by
    exact_mod_cast Scheme.Hom.degreeOver_ne_zero _ x.2
  apply mul_left_cancel₀ hx0
  rw [hdeg]
  ring

end GenericRank

section TotalConductor

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
  [QuasiCompact X.hom] [IsIntegral X.left]
  [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
  [QuasiCompact Y.hom] [IsIntegral Y.left]

/-- **The total conductor of a finite direct image**, the total conductor clause of
`FinitePushforwardConductorStatement`. For a
finite morphism `f : Y ⟶ X` of smooth integral curves over a finite field, of degree `n`, a
constructible complex `K` on `Y` and a closed point `x` of `X`: if `r(f_!K) = n r(K)` and
`deg x · s_x(f_!K) = Σ_y deg y · (s_y(K) + (δ_y + 1 - e_y) r(K))`, then
`deg x · a_x(f_!K) = Σ_y deg y · (a_y(K) + δ_y r(K))`. The proof combines these with the stalk
rank formula and the fundamental identity `Σ_y e_y deg y = n deg x`. -/
theorem degreeOver_mul_totalConductor_lowerShriek (f : Y ⟶ X) [IsFinite f.left]
    (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (x : X.left.finitePoints) :
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    let n : ℕ := Module.finrank X.left.functionField Y.left.functionField
    genericRank ℓ X.left ((boundedConstructibleLowerShriek ℓ f).obj K) =
        n * genericRank ℓ Y.left K →
      ((X.hom.degreeOver x.1 : ℝ) *
          localSwanTerm X.left ℓ ((boundedConstructibleLowerShriek ℓ f).obj K) x =
        ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x.1), (Y.hom.degreeOver y.1 : ℝ) *
          (localSwanTerm Y.left ℓ K y + ((curveDifferentExponent f.left y.1 : ℤ) + 1 -
            f.left.ramificationIndex y.1 : ℤ) * genericRank ℓ Y.left K)) →
      ((X.hom.degreeOver x.1 : ℝ) *
          totalConductor k ℓ X ((boundedConstructibleLowerShriek ℓ f).obj K) x =
        ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x.1), (Y.hom.degreeOver y.1 : ℝ) *
          (totalConductor k ℓ Y K y +
            (curveDifferentExponent f.left y.1 : ℝ) * genericRank ℓ Y.left K)) := by
  intro n hr hs
  set L := (boundedConstructibleLowerShriek ℓ f).obj K
  have hst := degreeOver_mul_stalkRank_lowerShriek ℓ f K x
  have hfund := sum_fibreFinset_ramificationIndex_mul_degreeOver f hgen x
  rw [finsum_finitePoints_fibre_eq_sum f x.1] at hst hs ⊢
  have hst' : (X.hom.degreeOver x.1 : ℝ) * (stalkRank k ℓ X L x : ℝ) =
      ∑ y ∈ fibreFinset f x.1, (Y.hom.degreeOver y.1 : ℝ) * (stalkRank k ℓ Y K y : ℝ) := by
    exact_mod_cast hst
  have hfund' : ∑ y ∈ fibreFinset f x.1,
      (f.left.ramificationIndex y.1 : ℝ) * (Y.hom.degreeOver y.1 : ℝ) =
      (n : ℝ) * (X.hom.degreeOver x.1 : ℝ) := by
    exact_mod_cast hfund
  have hr' : (genericRank ℓ X.left L : ℝ) = (n : ℝ) * (genericRank ℓ Y.left K : ℝ) := by
    exact_mod_cast hr
  have hsum : ∑ y ∈ fibreFinset f x.1, (Y.hom.degreeOver y.1 : ℝ) *
      (totalConductor k ℓ Y K y + (curveDifferentExponent f.left y.1 : ℝ) * genericRank ℓ Y.left K) =
      (∑ y ∈ fibreFinset f x.1, (Y.hom.degreeOver y.1 : ℝ) *
        (localSwanTerm Y.left ℓ K y + ((curveDifferentExponent f.left y.1 : ℤ) + 1 -
          f.left.ramificationIndex y.1 : ℤ) * genericRank ℓ Y.left K)) -
      ∑ y ∈ fibreFinset f x.1, (Y.hom.degreeOver y.1 : ℝ) * (stalkRank k ℓ Y K y : ℝ) +
      (∑ y ∈ fibreFinset f x.1,
        (f.left.ramificationIndex y.1 : ℝ) * (Y.hom.degreeOver y.1 : ℝ)) *
          (genericRank ℓ Y.left K : ℝ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [totalConductor]
    push_cast
    ring
  rw [hsum, hfund', ← hs, ← hst']
  simp only [totalConductor]
  rw [hr']
  ring

end TotalConductor

set_option synthInstance.maxHeartbeats 400000 in
/-- **Swan terms of a finite direct image.** The Swan clause of
`FinitePushforwardConductorStatement`, stated separately: for a finite morphism `f : Y → X` of smooth integral
curves over a finite field with separable extension of function fields, a constructible
complex `K` on `Y` and a closed point `x` of `X`,
`deg x · s_x(f_*K) = Σ_y deg y · (s_y(K) + (δ_y + 1 - e_y) r(K))`, the sum over the closed
points `y` of `Y` above `x`. -/
def FinitePushforwardSwanStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (_ : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField),
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    ∀ (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (x : X.left.finitePoints),
      (X.hom.degreeOver x.1 : ℝ) *
          localSwanTerm X.left ℓ ((boundedConstructibleLowerShriek ℓ f).obj K) x =
        ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x.1), (Y.hom.degreeOver y.1 : ℝ) *
          (localSwanTerm Y.left ℓ K y + ((curveDifferentExponent f.left y.1 : ℤ) + 1 -
            f.left.ramificationIndex y.1 : ℤ) * genericRank ℓ Y.left K)

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Riemann–Hurwitz formula with constant coefficients** (Raynaud 1965, §4, proof of
Lemme 1, p. 134, the formula of Hurwitz `χ(C') = [K' : K] χ(C) + d(K' : K)`, with the sign of the
different term as in `CurveRiemannHurwitzDifferentStatement`). The last clause of
`FinitePushforwardConductorStatement`, stated separately: for a
finite morphism `f : Y → X` of smooth integral curves over a finite field with separable
extension of function fields of degree `n` and `X` proper, the different exponents `δ_y` vanish
at all but finitely many closed points and
`χ_c(Y_k̄, ℚ̄_ℓ) = n χ_c(X_k̄, ℚ̄_ℓ) - Σ_y deg y · δ_y`. -/
def FinitePushforwardRiemannHurwitzStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (_ : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField),
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    let n : ℕ := Module.finrank X.left.functionField Y.left.functionField
    IsProper X.hom →
      (Function.support fun y : Y.left.finitePoints ↦ curveDifferentExponent f.left y.1).Finite ∧
      compactEulerCharacteristic k ℓ Y (𝟙_ (Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) =
        n * compactEulerCharacteristic k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) -
          ∑ᶠ y : Y.left.finitePoints,
            (Y.hom.degreeOver y.1 : ℤ) * (curveDifferentExponent f.left y.1 : ℤ)

/-- **Reduction of `FinitePushforwardConductorStatement`** to `LocalTermsStatement`, the Swan
clause `FinitePushforwardSwanStatement` and the Riemann–Hurwitz clause
`FinitePushforwardRiemannHurwitzStatement`. The generic rank, stalk rank, total conductor and
compact-support Euler characteristic clauses are proved from these inputs. -/
def FinitePushforwardConductorReductionStatement : Prop :=
  LocalTermsStatement.{u} → FinitePushforwardSwanStatement.{u} →
    FinitePushforwardRiemannHurwitzStatement.{u} → FinitePushforwardConductorStatement.{u}

/-- Proof of `FinitePushforwardConductorReductionStatement`. -/
theorem finitePushforwardConductorReduction :
    FinitePushforwardConductorReductionStatement.{u} := by
  intro hLT hSw hRH k _ _ ℓ _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ hgen hsep
  refine ⟨fun K ↦ ⟨genericRank_lowerShriek hLT f hgen hsep K, fun x ↦ ⟨?_, ?_, ?_⟩, ?_⟩,
    hRH k ℓ X Y f hgen hsep⟩
  · exact degreeOver_mul_stalkRank_lowerShriek ℓ f K x
  · exact hSw k ℓ X Y f hgen hsep K x
  · exact degreeOver_mul_totalConductor_lowerShriek f hgen K x
      (genericRank_lowerShriek hLT f hgen hsep K) (hSw k ℓ X Y f hgen hsep K x)
  · exact compactEulerCharacteristic_lowerShriek ℓ f K

end Langlands.Henniart.Laumon
