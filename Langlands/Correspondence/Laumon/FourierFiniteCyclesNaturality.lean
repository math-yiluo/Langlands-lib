import Langlands.Correspondence.Laumon.FourierFiniteCyclesFactorization
import Langlands.Correspondence.Laumon.PointStalkRestriction
import Langlands.Tactic.KernelApplication

/-!
# Naturality of the finite Fourier stalk restriction

The comparison on the identity chart of the trait is natural in the input complex. For a
natural proper exchange, the stalk restriction `RΦ_{η̄}(K') ⟶ RΦ(B_K[1])_{(∞, s̄)}` is natural
in `K`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance]
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory

namespace Langlands.Henniart.Laumon

set_option Elab.async false

section General

variable {C D : Type*} [Category C] [Category D]

/-- Naturality of a composite `(α ≪≫ S.mapIso γ).hom ≫ δ` from commuting squares for its three
factors. -/
theorem iso_trans_mapIso_comp_naturality {S : C ⥤ D}
    {a a' : D} {b b' c c' : C} {d d' : D}
    {α : a ≅ S.obj b} {α' : a' ≅ S.obj b'} {γ : b ≅ c} {γ' : b' ≅ c'}
    {δ : S.obj c ⟶ d} {δ' : S.obj c' ⟶ d'}
    {ga : a ⟶ a'} {gb : b ⟶ b'} {gc : c ⟶ c'} {gd : d ⟶ d'}
    (h₁ : ga ≫ α'.hom = α.hom ≫ S.map gb) (h₂ : gb ≫ γ'.hom = γ.hom ≫ gc)
    (h₃ : S.map gc ≫ δ' = δ ≫ gd) :
    ga ≫ (α' ≪≫ S.mapIso γ').hom ≫ δ' = ((α ≪≫ S.mapIso γ).hom ≫ δ) ≫ gd := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% h₁, ← S.map_comp_assoc, h₂, S.map_comp_assoc, h₃]

/-- Naturality of a composite `F.map m ≫ β` from a commuting square for `m` and one for `β`. -/
theorem map_comp_naturality {F : C ⥤ D}
    {x x' y y' : C} {z z' : D} {m : x ⟶ y} {m' : x' ⟶ y'} {β : F.obj y ⟶ z}
    {β' : F.obj y' ⟶ z'} {gx : x ⟶ x'} {gy : y ⟶ y'} {gz : z ⟶ z'}
    (h₁ : gx ≫ m' = m ≫ gy) (h₂ : F.map gy ≫ β' = β ≫ gz) :
    F.map gx ≫ F.map m' ≫ β' = (F.map m ≫ β) ≫ gz := by
  rw [← F.map_comp_assoc, h₁, F.map_comp_assoc, h₂, Category.assoc]

/-- `map_comp_naturality` for maps `t`, `t'` given by equations `t = F.map m ≫ β` and
`t' = F.map m' ≫ β'`. -/
theorem map_comp_naturality_of_eq {F : C ⥤ D}
    {x x' y y' : C} {z z' : D} {m : x ⟶ y} {m' : x' ⟶ y'} {β : F.obj y ⟶ z}
    {β' : F.obj y' ⟶ z'} {gx : x ⟶ x'} {gy : y ⟶ y'} {gz : z ⟶ z'}
    {t : F.obj x ⟶ z} {t' : F.obj x' ⟶ z'}
    (e : t = F.map m ≫ β) (e' : t' = F.map m' ≫ β')
    (h₁ : gx ≫ m' = m ≫ gy) (h₂ : F.map gy ≫ β' = β ≫ gz) :
    F.map gx ≫ t' = t ≫ gz := by
  subst e e'
  exact map_comp_naturality h₁ h₂

/-- A square `(c ≫ t) ≫ r = a ≫ b ≫ t'` from the images `P = a ≫ b` and `Q = c ≫ d` of the two
sides of an equation `P = Q` and a square `d ≫ t' = t ≫ r`. -/
theorem comp_eq_comp_of_map_comp {Φ₀ Φ₀' Φ₁ Φ₁' X X' : C}
    {P Q : Φ₀ ⟶ Φ₁'} {a : Φ₀ ⟶ Φ₀'} {b : Φ₀' ⟶ Φ₁'} {c : Φ₀ ⟶ Φ₁} {d : Φ₁ ⟶ Φ₁'}
    {t : Φ₁ ⟶ X} {t' : Φ₁' ⟶ X'} {r : X ⟶ X'}
    (h : P = Q) (mc₁ : P = a ≫ b) (mc₂ : Q = c ≫ d) (hn : d ≫ t' = t ≫ r) :
    (c ≫ t) ≫ r = a ≫ b ≫ t' := by
  subst mc₁ mc₂
  rw [Category.assoc, ← hn, ← Category.assoc, ← h, Category.assoc]

end General

section Schemes

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

/-- The restriction `L(x₂)^* C₂ ⟶ L(x₁)^* C₁` along a point `x₁` above `x₂ = x₁ ≫ c`, built from
a map `m : C₂ ⟶ Rc_* C₁` and the counit of `L(c)^* ⊣ Rc_*`, is natural in the pair `(C₁, C₂)`
for maps compatible with `m`. -/
theorem pointRestriction_naturality {P Y₁ Y₂ : Scheme.{u}} {x₁ : P ⟶ Y₁} {x₂ : P ⟶ Y₂}
    {c : Y₁ ⟶ Y₂} (hc : x₁ ≫ c = x₂) {C₁ C₁' : 𝔻(Y₁)} {C₂ C₂' : 𝔻(Y₂)}
    (m : C₂ ⟶ R((c)_*⟦Λ⟧).obj C₁) (m' : C₂' ⟶ R((c)_*⟦Λ⟧).obj C₁') (α : C₁ ⟶ C₁')
    (β : C₂ ⟶ C₂') (hm : m ≫ R((c)_*⟦Λ⟧).map α = β ≫ m') :
    (L((x₂)^*⟦Λ⟧).map m ≫ (leftDerivedUpperStarCompOfEq Λ hc).hom.app _ ≫
        L((x₁)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ c).counit.app C₁)) ≫
        L((x₁)^*⟦Λ⟧).map α =
      L((x₂)^*⟦Λ⟧).map β ≫ L((x₂)^*⟦Λ⟧).map m' ≫ (leftDerivedUpperStarCompOfEq Λ hc).hom.app _ ≫
        L((x₁)^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ c).counit.app C₁') :=
  pullback_counit_naturality (derivedUpperStarLowerStarAdjunction Λ c)
    (leftDerivedUpperStarCompOfEq Λ hc) m m' α β hm

end Schemes

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {κ : Type u} [Field κ] [Algebra k κ]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "ι" => endStrictRingHom κ
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing κ)))
local notation "p" => finiteFourierProjection k
local notation "π[" a "]" =>
  fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)

set_option maxHeartbeats 800000 in
/-- The realization of the transform as a shifted direct image is natural in the input. -/
theorem finiteFourierPushforwardHom_naturality (ψ : AddChar k (PadicAlgCl ℓ))
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') :
    (boundedConstructible _).ι.map ((boundedConstructibleArithmeticFourier k ℓ ψ).map g) ≫
        finiteFourierPushforwardHom ℓ ψ K' =
      finiteFourierPushforwardHom ℓ ψ K ≫
        R((p)_*⟦Λ⟧).map (finiteFourierShiftedKernelMap ℓ ψ g) := by
  have h₁ := ((boundedConstructible _).ι.commShiftIso (1 : ℤ)).hom.naturality
    ((boundedConstructibleLowerStarOfIsProper ℓ
      ((fourierProjectionCompactification k).overG (f := fourierSecondProjection k))).map
        ((fourierKernelZeroExtension k ℓ ψ).map g))
  have h₂ := (boundedConstructibleLowerStarOfIsProperCompatibility ℓ
      ((fourierProjectionCompactification k).overG (f := fourierSecondProjection k))).hom.naturality
    ((fourierKernelZeroExtension k ℓ ψ).map g)
  have h₃ := ((R((p)_*⟦Λ⟧)).commShiftIso (1 : ℤ)).inv.naturality
    ((boundedConstructible _).ι.map ((fourierKernelZeroExtension k ℓ ψ).map g))
  exact_opaque_unfolding [finiteFourierPushforwardHom, boundedConstructibleArithmeticFourier,
      AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructibleLowerShriekOfCompactification,
      AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructibleLowerStarOfIsProper,
      fourierKernelZeroExtension, finiteFourierShiftedKernelMap, finiteFourierShiftedKernel]
    [CategoryTheory.Functor.leftDerivedFunctor, CategoryTheory.Functor.rightDerivedFunctor,
      CategoryTheory.shiftFunctor]
    (iso_trans_mapIso_comp_naturality h₁ h₂ h₃)

set_option maxHeartbeats 800000 in
/-- The arithmetic comparison on the trait is natural in the input. -/
theorem finiteFourierArithmeticComparison_naturality (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') :
    finiteFourierTargetComplexMap ℓ ψ a g ≫ finiteFourierArithmeticComparison ℓ ψ a K' =
      finiteFourierArithmeticComparison ℓ ψ a K ≫
        R((π[a])_*⟦Λ⟧).map (finiteFourierChartKernelMap ℓ ψ a g) := by
  have h₁ := finiteFourierPushforwardHom_naturality ℓ ψ g
  have h₂ := (baseChangeMap Λ (IsPullback.of_hasPullback (finiteFourierProjection k)
    (finiteFourierTargetTrait k κ a)).toCommSq).naturality (finiteFourierShiftedKernelMap ℓ ψ g)
  exact_opaque_unfolding [finiteFourierTargetComplexMap, finiteFourierArithmeticComparison,
      finiteFourierChartKernelMap, finiteFourierTargetComplex, finiteFourierChartKernel]
    [CategoryTheory.Functor.leftDerivedFunctor, CategoryTheory.Functor.rightDerivedFunctor]
    (map_comp_naturality h₁ h₂)

set_option maxHeartbeats 800000 in
/-- The comparison on the identity chart of the trait is natural in the input. -/
theorem finiteFourierTargetComparison_naturality (ψ : AddChar k (PadicAlgCl ℓ)) (a : κ)
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') :
    L((strictChartProjection ι f₀)^*⟦Λ⟧).map (finiteFourierTargetComplexMap ℓ ψ a g) ≫
        finiteFourierTargetComparison ℓ ψ a K' =
      finiteFourierTargetComparison ℓ ψ a K ≫
        R((finiteFourierChartMap k a)_*⟦Λ⟧).map
          (L((strictChartProjection ι π[a])^*⟦Λ⟧).map (finiteFourierChartKernelMap ℓ ψ a g)) := by
  have e := finiteFourierTargetComparison_eq_chartKernel ℓ ψ a K
  have e' := finiteFourierTargetComparison_eq_chartKernel ℓ ψ a K'
  have h₁ := finiteFourierArithmeticComparison_naturality ℓ ψ a g
  have h₂ := (baseChangeMap Λ (strictChartProjectionSquare ι (f₂ := f₀) π[a]
    (Category.comp_id _))).naturality (finiteFourierChartKernelMap ℓ ψ a g)
  exact_opaque_unfolding [strictChartPullback]
    [CategoryTheory.Functor.leftDerivedFunctor, CategoryTheory.Functor.rightDerivedFunctor]
    (map_comp_naturality_of_eq e e' h₁ h₂)

set_option maxHeartbeats 1000000 in
/-- For a natural proper exchange along the strict finite chart, the finite Fourier stalk
restriction is natural in the input complex. -/
theorem finiteFourierStalkRestriction_naturality {a : κ} {S : VanishingCyclesMaps ι π[a]}
    {T : VanishingCyclesMaps ι f₀} (hT : T.IsSystem)
    {t : ∀ K, VanishingCyclesExchangeThird ι π[a] (Category.comp_id _) Λ K}
    (ht : IsNaturalVanishingCyclesProperExchange ι π[a] (Category.comp_id _) Λ S T t)
    (ψ : AddChar k (PadicAlgCl ℓ)) {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') :
    finiteFourierStalkRestriction ℓ T ψ a K
          (t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K))) ≫
        L((finiteFourierInfinityStrictPoint k a)^*⟦Λ⟧).map
          (S.map Λ (L((strictChartProjection ι π[a])^*⟦Λ⟧).map
            (finiteFourierChartKernelMap ℓ ψ a g))) =
      L((finiteFourierTargetPoint κ)^*⟦Λ⟧).map
          (T.map Λ (L((strictChartProjection ι f₀)^*⟦Λ⟧).map
            (finiteFourierTargetComplexMap ℓ ψ a g))) ≫
        finiteFourierStalkRestriction ℓ T ψ a K'
          (t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K'))) := by
  have hN := finiteFourierTargetComparison_naturality ℓ ψ a g
  have hP := congrArg (T.map Λ) hN
  have mc₁ := hT.1.2.2 Λ (L((strictChartProjection ι f₀)^*⟦Λ⟧).map
    (finiteFourierTargetComplexMap ℓ ψ a g)) (finiteFourierTargetComparison ℓ ψ a K')
  have mc₂ := hT.1.2.2 Λ (finiteFourierTargetComparison ℓ ψ a K)
    (R((finiteFourierChartMap k a)_*⟦Λ⟧).map
      (L((strictChartProjection ι π[a])^*⟦Λ⟧).map (finiteFourierChartKernelMap ℓ ψ a g)))
  have hn := ht.2.1 (L((strictChartProjection ι π[a])^*⟦Λ⟧).map
    (finiteFourierChartKernelMap ℓ ψ a g))
  have key := pointRestriction_naturality Λ (finiteFourierInfinityStrictPoint_comp k a)
    (C₁ := finiteFourierChartVanishingCycles ℓ ψ a K)
    (C₁' := finiteFourierChartVanishingCycles ℓ ψ a K')
    (C₂ := finiteFourierTargetVanishingCycles ℓ ψ a K)
    (C₂' := finiteFourierTargetVanishingCycles ℓ ψ a K')
    (dom_hom% L((finiteFourierTargetPoint κ)^*⟦Λ⟧), finiteFourierTargetVanishingCycles ℓ ψ a K,
      R((finiteFourierChartSpecialMap k a)_*⟦Λ⟧).obj (finiteFourierChartVanishingCycles ℓ ψ a K),
      (T.map Λ (finiteFourierTargetComparison ℓ ψ a K) ≫
        t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K))))
    (dom_hom% L((finiteFourierTargetPoint κ)^*⟦Λ⟧), finiteFourierTargetVanishingCycles ℓ ψ a K',
      R((finiteFourierChartSpecialMap k a)_*⟦Λ⟧).obj (finiteFourierChartVanishingCycles ℓ ψ a K'),
      (T.map Λ (finiteFourierTargetComparison ℓ ψ a K') ≫
        t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K'))))
    (S.map Λ (L((strictChartProjection ι π[a])^*⟦Λ⟧).map (finiteFourierChartKernelMap ℓ ψ a g)))
    (T.map Λ (L((strictChartProjection ι f₀)^*⟦Λ⟧).map (finiteFourierTargetComplexMap ℓ ψ a g)))
  note_dom key' := key
  · clear key
    exact_opaque_unfolding [strictChartPullback, vanishingCycles, finiteFourierChartVanishingCycles,
        finiteFourierTargetVanishingCycles, VanishingCyclesExchangeThird]
      [CategoryTheory.Functor.leftDerivedFunctor, CategoryTheory.Functor.rightDerivedFunctor]
      (comp_eq_comp_of_map_comp hP mc₁ mc₂ hn)
  exact_conv key'

end Langlands.Henniart.Laumon
