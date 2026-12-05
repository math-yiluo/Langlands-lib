import Langlands.Correspondence.Laumon.LocalFourierChartStalkTransfer
import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroStalkComparison
import Langlands.Correspondence.Laumon.LocalFourierStalkCanonicity
import Langlands.Correspondence.Laumon.LocalFourierNearby
import Langlands.AlgebraicGeometry.ProEtaleZeroExtensionDisjointPullback
import Langlands.Correspondence.Laumon.EndTraitBoundary

/-!
# The local Fourier transform at `(∞,0')` as vanishing cycles of the global transform

For a lisse `F` on `𝔾_m` whose restriction to the punctured trait at `∞` is `V`, the degree-one
nearby stalk defining `F^(∞,0')(V)` is equivariantly isomorphic to the degree `-1` stalk at the
target origin of the vanishing cycles of the Fourier transform of `j_!F[1]` on the identity chart
of the target trait. The chart comparison of Laumon's Lemme (2.4.2.1)(ii) identifies the local
stalk with the global stalk at `(∞, s̄)`, and Proposition (2.3.2.1) identifies that global stalk
with the vanishing cycles of the transform at `0'`. The two systems of vanishing-cycles maps on
the global chart give the same action at `(∞, s̄)`, where the global kernel has zero stalk.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Equivariant

variable {R : Type*} [Ring R] {G : Type*}

/-- Equivariant isomorphism is symmetric. -/
theorem IsEquivariantlyIsomorphic.symm {M N : ModuleCat.{u + 1} R} {ρ : G → (M ⟶ M)}
    {ρ' : G → (N ⟶ N)} (h : IsEquivariantlyIsomorphic ρ ρ') : IsEquivariantlyIsomorphic ρ' ρ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g => ?_⟩
  rw [Iso.symm_hom, Iso.comp_inv_eq]
  simp only [Category.assoc, he g, Iso.inv_hom_id_assoc]

/-- Equivariant isomorphism is transitive. -/
theorem IsEquivariantlyIsomorphic.trans {M N P : ModuleCat.{u + 1} R} {ρ : G → (M ⟶ M)}
    {ρ' : G → (N ⟶ N)} {ρ'' : G → (P ⟶ P)} (h : IsEquivariantlyIsomorphic ρ ρ')
    (h' : IsEquivariantlyIsomorphic ρ' ρ'') : IsEquivariantlyIsomorphic ρ ρ'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e ≪≫ e', fun g => ?_⟩
  rw [Iso.trans_hom, Category.assoc, reassoc_of% (he g), he' g]

/-- Equal families of endomorphisms are equivariantly isomorphic. -/
theorem IsEquivariantlyIsomorphic.of_eq {M : ModuleCat.{u + 1} R} {ρ ρ' : G → (M ⟶ M)}
    (h : ρ = ρ') : IsEquivariantlyIsomorphic ρ ρ' :=
  ⟨Iso.refl M, fun g => by rw [h, Iso.refl_hom, Category.id_comp, Category.comp_id]⟩

end Equivariant

section RationalPoints

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}

/-- The stalk actions at the lifts of two equal rational points are equivariantly isomorphic. -/
theorem isEquivariantlyIsomorphic_rationalPointStalkAction_of_eq
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    {x₀ x₁ : Spec (.of k) ⟶ X} (h : x₀ = x₁)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (hx₁ : x₁ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))) (n : ℤ) :
    IsEquivariantlyIsomorphic
      (fun σ => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (rationalPointStalkAction Λ C act x₀ hx₀ σ))
      (fun σ => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (rationalPointStalkAction Λ C act x₁ hx₁ σ)) := by
  subst h
  exact IsEquivariantlyIsomorphic.of_eq rfl

/-- A pulled-back object vanishes after a further pullback along an endomorphism `s` of the
target, if `a ≫ s = r ≫ a` and its pullback along `a` vanishes. -/
private theorem isZero_pullback_of_commSq {Y Z : Scheme.{u}} {a : Y ⟶ Z} {s : Z ⟶ Z}
    {r : Y ⟶ Y} (h : a ≫ s = r ≫ a)
    {M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))} (hz : IsZero (L((a)^*⟦Λ⟧).obj M)) :
    IsZero (L((a)^*⟦Λ⟧).obj (L((s)^*⟦Λ⟧).obj M)) :=
  (L((r)^*⟦Λ⟧).map_isZero hz).of_iso ((pullbackSquareComparison Λ (CommSq.mk h)).symm.app M)

set_option maxHeartbeats 400000 in
/-- **Canonicity of the stalk action at a rational point with zero special stalk.** Two
equivariant systems of vanishing-cycles maps give the same action on the stalk of the vanishing
cycles of `B` at the lift of a rational point at which the special restriction of `B` has zero
stalk. -/
theorem rationalPointStalkAction_eq_of_isZero
    (S S' : VanishingCyclesMaps (endStrictRingHom k) f)
    (hS : S.IsEquivariant) (hS' : S'.IsEquivariant)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (hz : IsZero (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).obj
      (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj
        (strictChartPullback Λ (endStrictRingHom k) f B))))
    (σ : Gal(endGenericClosure k/endField k)) :
    rationalPointStalkAction Λ (vanishingCycles Λ (ι := endStrictRingHom k) f B) (S.act Λ B)
        x₀ hx₀ σ =
      rationalPointStalkAction Λ (vanishingCycles Λ (ι := endStrictRingHom k) f B) (S'.act Λ B)
        x₀ hx₀ σ :=
  pointStalkAction_congr Λ _ _ (S.act Λ B) (S'.act Λ B) σ
    (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois x₀ hx₀ σ)
    (VanishingCyclesMaps.map_act_eq_of_isZero Λ _ S S' hS hS' B σ
      (strictRingGalois_comp_endStrictRingHom σ)
      (isZero_pullback_of_commSq Λ (rationalStrictChartPoint_galois x₀ hx₀ σ) hz))

end RationalPoints

section InfinityPoint

variable {k : Type u} [Field k]

/-- The rational point `(∞, a)` of the finite chart lies on the section at infinity. -/
theorem finiteFourierInfinityPoint_comp_fst (a : k) :
    finiteFourierInfinityPoint k a ≫
        pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k k a) =
      endClosedPoint k ≫ finiteFourierTargetTrait k k a ≫ finiteFourierInfinity k := by
  simp only [finiteFourierInfinityPoint, finiteFourierInfinitySection, Category.assoc,
    pullback.lift_fst]

/-- The point `(∞, s̄)` of the special fibre of the strict finite chart misses the open
`A × A'` of `D × A'`. -/
theorem disjoint_range_finiteFourierInfinityStrictPoint (a : k) :
    Disjoint (Set.range (fourierProjectionCompactification k).i.base)
      (Set.range (finiteFourierInfinityStrictPoint k a ≫
        fourierChartSpecialToArithmetic (finiteFourierProjection k)
          (finiteFourierTargetTrait k k a)).base) := by
  have e : finiteFourierInfinityStrictPoint k a ≫
      fourierChartSpecialToArithmetic (finiteFourierProjection k)
        (finiteFourierTargetTrait k k a) =
      (Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ endClosedPoint k ≫
        finiteFourierTargetTrait k k a) ≫ finiteFourierInfinity k := by
    refine (rationalStrictChartPoint_i_projection_assoc k (finiteFourierInfinityPoint k a)
      (finiteFourierInfinityPoint_comp k a)
      (pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k k a))).trans ?_
    rw [finiteFourierInfinityPoint_comp_fst]
    simp only [Category.assoc]
  have hd : Disjoint (Set.range (fourierProjectionCompactification k).i.base)
      (Set.range (finiteFourierInfinity k).base) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ hw
    have hw' : (fourierProjectionCompactification k).i.base w ∈
        Set.range (ProjectiveLine.infinity (affineLine k)).base := hw
    rw [ProjectiveLine.range_infinity] at hw'
    exact hw' ⟨(fourierPlaneIsoRelativeLine k).hom.base w, rfl⟩
  rw [e]
  refine hd.mono_right ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨(Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ endClosedPoint k ≫
    finiteFourierTargetTrait k k a).base z, rfl⟩

end InfinityPoint

section KernelAtInfinity

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The special restriction of the finite chart kernel `B_K[1]` has zero stalk at every point
whose image in `D × A'` misses the open `A × A'` of definition of the kernel. -/
theorem isZero_finiteFourierChartKernel_pointStalk_of_disjoint (ψ : AddChar k (PadicAlgCl ℓ))
    {κ : Type u} [Field κ] [Algebra k κ] (a : κ) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    {F : Type u} [CommRing F]
    (y : Spec (.of F) ⟶
      fourierChartSpecial (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
    (hy : Disjoint (Set.range (fourierProjectionCompactification k).i.base)
      (Set.range (y ≫ fourierChartSpecialToArithmetic (finiteFourierProjection k)
        (finiteFourierTargetTrait k κ a)).base)) :
    IsZero (L((y)^*⟦Λ⟧).obj (L(((traitNearbyModel (endStrictRingHom κ)
        (fourierTraitProjection (finiteFourierProjection k)
          (finiteFourierTargetTrait k κ a))).i)^*⟦Λ⟧).obj
      (strictChartPullback Λ (endStrictRingHom κ)
        (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a))
        (finiteFourierChartKernel ℓ ψ a K)))) := by
  let f := fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)
  let i := (traitNearbyModel (endStrictRingHom κ) f).i
  let p := strictChartProjection (endStrictRingHom κ) f
  let q := pullback.fst (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)
  let Z := finiteFourierShiftedKernel ℓ ψ K
  have hz := Langlands.ProEtale.isZero_leftDerivedUpperStar_obj_shift_openImmersionLowerShriek Λ
    ((fourierProjectionCompactification k).overI (f := fourierSecondProjection k)).left
    (y ≫ i ≫ p ≫ q) hy
    ((MonoidalCategory.tensorRight (arithmeticFourierKernel k ℓ ψ)).obj
      ((boundedConstructibleUpperStar Λ ℓ (fourierFirstProjection k)).obj K)).obj 1
  exact hz.of_iso
    (L((y)^*⟦Λ⟧).mapIso (L((i)^*⟦Λ⟧).mapIso ((leftDerivedUpperStarComp Λ p q).app Z).symm ≪≫
        ((leftDerivedUpperStarComp Λ i (p ≫ q)).app Z).symm) ≪≫
      ((leftDerivedUpperStarComp Λ y (i ≫ p ≫ q)).app Z).symm)

end KernelAtInfinity

section Transfer

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The arithmetic action, through a system `T` of vanishing-cycles maps on the identity chart
of the target trait at `a`, on the degree `-1` stalk at `a` of the vanishing cycles of the
Fourier transform of `K`. -/
abbrev finiteFourierTargetStalkAction (a : k)
    (T : VanishingCyclesMaps (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (σ : Gal(endGenericClosure k/endField k)) :
    pointStalkCohomology Λ (𝟙 (Spec (.of (endRing k))))
        (finiteFourierTargetVanishingCycles ℓ ψ a K) (finiteFourierTargetPoint k) (-1) ⟶
      pointStalkCohomology Λ (𝟙 (Spec (.of (endRing k))))
        (finiteFourierTargetVanishingCycles ℓ ψ a K) (finiteFourierTargetPoint k) (-1) :=
  (DerivedCategory.homologyFunctor _ (-1)).map
    (rationalPointStalkAction Λ (finiteFourierTargetVanishingCycles ℓ ψ a K)
      (T.act Λ (finiteFourierTargetComplex ℓ ψ a K))
      (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ)

/-- **Nearby stalk and global stalk.** An invertible chart comparison `Θ` that is equivariant
for a global system `S` and a local system `T` gives an equivariant isomorphism between the
degree-one nearby stalk defining `F^φ(V)` and the degree `-1` stalk of the global vanishing
cycles at the image of the closed pair. -/
theorem localFourierNearbyStalkAction_isEquivariantlyIsomorphic_global (φ : LocalFourierPhase)
    (S : VanishingCyclesMaps (endStrictRingHom k) (φ.globalChart k)) (T : LocalFourierSystem k)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (Θ : L((strictChartSpecialMap (endStrictRingHom k) (localFourierGlobalChartMap k φ)
        (localFourierGlobalChartMap_comp k φ))^*⟦Λ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ φ K) ⟶
      (vanishingCycles Λ (ι := endStrictRingHom k) (localFourierChart k)
        ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V))) ⟦(2 : ℤ)⟧) (hI : IsIso Θ)
    (hΘ : IsLocalFourierChartEquivariant ℓ ψ φ S T K
      ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)) Θ) :
    IsEquivariantlyIsomorphic (localFourierNearbyStalkAction ℓ ψ φ (localFourierInput ℓ V))
      (fun σ => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (localFourierGlobalStalkAction ℓ ψ φ S K σ)) :=
  haveI := hI
  IsEquivariantlyIsomorphic.trans
    ⟨localFourierNearbyComparisonIso ℓ ψ φ (localFourierInput ℓ V),
      localFourierNearbyComparisonIso_equivariant ℓ ψ φ (localFourierInput ℓ V) T⟩
    (IsEquivariantlyIsomorphic.symm ⟨localFourierChartStalkIso ℓ ψ φ K V Θ,
      localFourierChartStalkIso_hom_comm ℓ ψ φ S T K V Θ hΘ⟩)

/-- At `(∞,0')` the image of the closed pair in the global chart is the point `(∞, 0)` of the
finite chart, so the global stalk action is the stalk action at that point. -/
theorem localFourierGlobalStalkAction_infinityZero_isEquivariantlyIsomorphic
    (S : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .infinityZero))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    IsEquivariantlyIsomorphic
      (fun σ => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (localFourierGlobalStalkAction ℓ ψ .infinityZero S K σ))
      (fun σ => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K)
          (S.act Λ (finiteFourierChartKernel ℓ ψ (0 : k) K))
          (finiteFourierInfinityPoint k (0 : k)) (finiteFourierInfinityPoint_comp k (0 : k)) σ)) :=
  isEquivariantlyIsomorphic_rationalPointStalkAction_of_eq Λ
    (localFourierGlobalVanishingCycles ℓ ψ .infinityZero K)
    (S.act Λ ((localFourierGlobalKernelFunctor ℓ ψ .infinityZero).obj K))
    (localFourierGlobalPoint_infinityZero k) (localFourierGlobalPoint_comp k .infinityZero)
    (finiteFourierInfinityPoint_comp k (0 : k)) (-1)

/-- **The finite-cycle comparison at `(∞, s̄)`.** Let `S` and `S'` be systems on the finite chart
at `a` that both satisfy `VanishingCyclesMaps.IsEquivariant`, and let `(S', T, t)` separately
satisfy the comparison `IsFiniteFourierStalkComparison` of Proposition (2.3.2.1) for `K`; of its
conditions the proof uses two: the restriction `finiteFourierStalkRestriction` from the target
stalk to the finite-chart stalk is invertible, and the map it induces intertwines the actions of
`T` and `S'`. Then the stalk
action of `S` at `(∞, a)` on the degree `-1` stalk of the vanishing cycles of `B_K[1]` is
equivariantly isomorphic to the action of `T` on the degree `-1` stalk at `a` of the vanishing
cycles of the transform: the kernel has zero special stalk at `(∞, s̄)`, so the two equivariance
hypotheses make `S` and `S'` act in the same way there. -/
theorem finiteFourierInfinityStalkAction_isEquivariantlyIsomorphic (a : k)
    (S S' : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k a)))
    (T : VanishingCyclesMaps (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))))
    (hS : S.IsEquivariant) (hS' : S'.IsEquivariant)
    (t : ∀ K : Dᵇc((fourierLine k).left)⟦Λ⟧, FiniteFourierExchangeThird ℓ ψ a K)
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (hc : IsFiniteFourierStalkComparison ℓ ψ a S' T t K) :
    IsEquivariantlyIsomorphic
      (fun σ => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ a K)
          (S.act Λ (finiteFourierChartKernel ℓ ψ a K))
          (finiteFourierInfinityPoint k a) (finiteFourierInfinityPoint_comp k a) σ))
      (finiteFourierTargetStalkAction ℓ ψ a T K) := by
  obtain ⟨-, -, hr, hrσ, -⟩ := hc
  have hz := isZero_finiteFourierChartKernel_pointStalk_of_disjoint ℓ ψ a K
    (finiteFourierInfinityStrictPoint k a) (disjoint_range_finiteFourierInfinityStrictPoint a)
  have h₁ : IsEquivariantlyIsomorphic
      (fun σ => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ a K)
          (S.act Λ (finiteFourierChartKernel ℓ ψ a K))
          (finiteFourierInfinityPoint k a) (finiteFourierInfinityPoint_comp k a) σ))
      (fun σ => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ a K)
          (S'.act Λ (finiteFourierChartKernel ℓ ψ a K))
          (finiteFourierInfinityPoint k a) (finiteFourierInfinityPoint_comp k a) σ)) :=
    IsEquivariantlyIsomorphic.of_eq (funext fun σ => congrArg
      (fun m => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map m)
      (rationalPointStalkAction_eq_of_isZero Λ S S' hS hS'
        (finiteFourierChartKernel ℓ ψ a K) (finiteFourierInfinityPoint k a)
        (finiteFourierInfinityPoint_comp k a) hz σ))
  have h₂ : IsEquivariantlyIsomorphic (finiteFourierTargetStalkAction ℓ ψ a T K)
      (fun σ => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map
        (rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ a K)
          (S'.act Λ (finiteFourierChartKernel ℓ ψ a K))
          (finiteFourierInfinityPoint k a) (finiteFourierInfinityPoint_comp k a) σ)) := by
    have := hr
    refine ⟨(DerivedCategory.homologyFunctor _ (-1)).mapIso
      (asIso (pointComplexMap Λ (finiteFourierStalkRestriction ℓ T ψ a K (t K)))), fun σ => ?_⟩
    simp only [finiteFourierTargetStalkAction, Functor.mapIso_hom, asIso_hom,
      ← Functor.map_comp]
    exact congrArg
      (fun m => (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) (-1)).map m)
      (hrσ σ).symm
  exact h₁.trans h₂.symm

/-- **The `(∞,0')` transfer.** Under Laumon's Lemme (2.4.2.1) and Proposition (2.3.2.1), for a
complex `K` on `𝔸¹` representing `V` at `(∞,0')`, the degree-one nearby stalk defining
`F^(∞,0')(V)` is equivariantly isomorphic to the degree `-1` stalk at `0'` of the vanishing cycles
of the transform of `K`, for some compatible system on the identity chart of the target trait. -/
theorem localFourierInfinityZeroNearby_isEquivariantlyIsomorphic_of_representative
    (hChart : LocalFourierChartComparisonStatement.{u})
    (hFin : FourierFiniteVanishingCyclesStatement.{u})
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity))
    (e : LocalFourierRepresentative ℓ K V .infinityZero) :
    ∃ T : VanishingCyclesMaps (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))), T.IsSystem ∧
      IsEquivariantlyIsomorphic
        (localFourierNearbyStalkAction ℓ ψ .infinityZero (localFourierInput ℓ V))
        (finiteFourierTargetStalkAction ℓ ψ (0 : k) T K) := by
  obtain ⟨-, S, T, bc, hS, hK⟩ := hChart k ℓ ψ .infinityZero
  obtain ⟨t, -, hV⟩ := hK K
  obtain ⟨θ, -, hIso, hEq⟩ := hV V e
  obtain ⟨-, S', T', hS', hT', t', hc⟩ := hFin k ℓ ψ k (0 : k)
  exact ⟨T', hT',
    ((localFourierNearbyStalkAction_isEquivariantlyIsomorphic_global ℓ ψ .infinityZero S T
      K V _ hIso hEq).trans
      (localFourierGlobalStalkAction_infinityZero_isEquivariantlyIsomorphic ℓ ψ S K)).trans
      (finiteFourierInfinityStalkAction_isEquivariantlyIsomorphic ℓ ψ (0 : k) S S' T' hS.2.1
        hS'.2.1 t' K (hc K))⟩

/-- **The `(∞,0')` transfer for `j_!F[1]`.** For a lisse `F` on `𝔾_m` with restriction `V` to
the punctured trait at `∞`, the degree-one nearby stalk defining `F^(∞,0')(V)` is equivariantly
isomorphic to the degree `-1` stalk at `0'` of the vanishing cycles of the transform of
`j_!F[1]`, under Laumon's Lemme (2.4.2.1) and Proposition (2.3.2.1). -/
theorem localFourierInfinityZeroNearby_isEquivariantlyIsomorphic
    (hChart : LocalFourierChartComparisonStatement.{u})
    (hFin : FourierFiniteVanishingCyclesStatement.{u})
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity))
    (a : F.upperStar ℓ (puncturedEndToGm k .infinity) ≅ V) :
    ∃ T : VanishingCyclesMaps (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))), T.IsSystem ∧
      IsEquivariantlyIsomorphic
        (localFourierNearbyStalkAction ℓ ψ .infinityZero (localFourierInput ℓ V))
        (finiteFourierTargetStalkAction ℓ ψ (0 : k) T (zeroExtendedShift k ℓ F)) :=
  localFourierInfinityZeroNearby_isEquivariantlyIsomorphic_of_representative ℓ ψ hChart hFin
    (zeroExtendedShift k ℓ F) V (zeroExtendedShiftInfinityRepresentative ℓ F V a)

end Transfer

end Langlands.Henniart.Laumon
