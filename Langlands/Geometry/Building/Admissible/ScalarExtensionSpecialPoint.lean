import Langlands.Geometry.Building.Admissible.ScalarExtensionChevalleyFixed
import Langlands.Geometry.Building.Admissible.ScalarExtensionZeroRootValue
import Langlands.Geometry.Building.Admissible.SplitAdaptedSpecialPoint
import Langlands.Geometry.Building.IntegerValuationChamberBounded
import Langlands.GroupScheme.Rational.QuasiSplitRootRestriction
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Special points after a further ramified extension of a splitting field -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

section RelativeDirections

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)

private theorem parallel_root_value_zero
    (hderiv : AffineRootSystem.derivativeRoots B.affineRoots = Set.range (rootForm B.i))
    (x : B.Apartment) (hx : AffineRootSystem.IsSpecialPoint B.affineRoots x)
    (b : relativeRoots B.i) :
    ∃ a : relativeRoots B.i, LinearMap.ker (rootForm B.i a) = LinearMap.ker (rootForm B.i b) ∧
      ∃ u ∈ B.rootGroup a, x.val a u = 0 := by
  have hb : rootForm B.i b ∈ AffineRootSystem.derivativeRoots B.affineRoots := by
    rw [hderiv]
    exact Set.mem_range_self b
  obtain ⟨ψ, hψ, hψlin⟩ := AffineRootSystem.mem_derivativeRoots.mp hb
  obtain ⟨ζ, ⟨hζ, hζx⟩, hker⟩ :=
    (AffineRootSystem.isSpecialPoint_iff_ker (fun _ => B.linear_ne_zero_affineRoots) x).mp hx ψ hψ
  change ζ x = 0 at hζx
  have hζext := B.apartment.affineRoots_subset_extendedAffineRoots hζ
  rw [← B.reflectionAffineRoots_eq] at hζext
  obtain ⟨a, u, hu, hu1, rfl⟩ := hζext
  rw [hψlin, B.reflectionFunctional_linear] at hker
  refine ⟨a, hker.symm, u, hu, ?_⟩
  rw [← B.coe_reflectionFunctional_apply hu hu1 x, hζx, WithTop.coe_zero]

private theorem eval_relation_of_parallel
    (a b : relativeRoots B.i)
    (hker : LinearMap.ker (rootForm B.i a) = LinearMap.ker (rootForm B.i b)) :
    ∃ z : ℤ, ∀ w : V B.S, 2 * eval B.S b w = z * eval B.S a w := by
  let x : B.Apartment := Classical.arbitrary B.Apartment
  obtain ⟨u, hu, hfinite⟩ := x.isValuation.exists_ne_top a.property
  have hu1 : u ≠ 1 := fun h =>
    hfinite ((x.isValuation.eq_top_iff a a.property u hu).mpr h)
  let hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨p, hp⟩ := B.hasOppositeFactorPairs a a.property u hu hu1
  let ν := hp.coroot B.i hS a.property.1 hu hu1
  have hν : latticePairing B.S a ν = 2 := (hp.coroot_spec B.i hS a.property.1 hu hu1).1
  let c : V B.S := (1 : ℝ) ⊗ₜ[ℤ] ν
  have hc : eval B.S a c = 2 := by simp [c, hν]
  refine ⟨latticePairing B.S b ν, fun w => ?_⟩
  let d := (2 : ℝ) • w - eval B.S a w • c
  have ha : (rootAnnihilator B.i).mkQ d ∈ LinearMap.ker (rootForm B.i a) := by
    rw [LinearMap.mem_ker]
    change eval B.S a d = 0
    dsimp only [d]
    rw [map_sub, map_smul, map_smul, hc]
    simp only [smul_eq_mul]
    ring
  rw [hker, LinearMap.mem_ker] at ha
  change eval B.S b d = 0 at ha
  dsimp only [d] at ha
  rw [map_sub, map_smul, map_smul, show eval B.S b c = (latticePairing B.S b ν : ℝ) by
    simp [c]] at ha
  simpa only [smul_eq_mul, sub_eq_zero, mul_comm (eval B.S a w)] using ha

end RelativeDirections

section ChevalleySpecialness

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v G)
  (P : GaloisCompatiblePinningData k ℓ G) (s : B.S ⟶ P.torus)

local notation "b" => algebraBaseMap k ℓ
local notation "G_ℓ" => baseChanged k ℓ G
local notation "T_ℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "t_ℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion
local notation "s_ℓ" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s
local notation "a_ℓ" a => characterLattice.baseChange b B.S a

private instance specialExtensionAffine : IsAffineHom (G_ℓ).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

variable (vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))) (hv : Function.Surjective vℓ)
  [Mono (CategoryTheory.Functor.map
    (GroupScheme.baseChange (algebraBaseMap k ℓ)) P.inclusion).hom.hom.left]

private theorem even_eval_of_fixed_root
    (hG : IsConnectedReductive G_ℓ) (hT : IsSplitTorus (T_ℓ).toGrp)
    (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (C : CentralizerDatum (S := T_ℓ) t_ℓ) (hω : IntegerValuation.IsOmegaCompatible vℓ D C)
    (H : Subgroup (ℓ ≃ₐ[k] ℓ))
    (hH : ∀ σ ∈ H, ∀ χ, characterLattice.galoisRepresentation k ℓ P.torus σ χ = χ)
    (hZ : ∀ c : ℓ, c ≠ 0 → (∀ σ ∈ H, σ c = c) →
      ∃ n : ℤ, IntegerValuation.additiveOrder vℓ c = (((4 * n : ℤ) : ℝ) : WithTop ℝ))
    (y : D.Apartment) (w : V B.S)
    (hw : scalarExtensionDirection ℓ s w +ᵥ (ChevalleyOrigin.origin P vℓ hv hG hT ht D).val =
      y.val)
    (a : characterLattice B.S) (χ : characterLattice T_ℓ) (hχ : χ ∈ relativeRoots (T := T_ℓ) t_ℓ)
    (m : ℕ) (hm : m = 1 ∨ m = 2) (hχres : s_ℓ ≫ χ = m • (a_ℓ a))
    {X : rationalPoints G_ℓ} (hX : X ∈ rootGroupPoints (S := T_ℓ) t_ℓ χ)
    (hX1 : X ≠ 1) (hXH : X ∈ ChevalleyOrigin.fixedPoints G H) (hzero : y.val χ X = 0) :
    ∃ n : ℤ, eval B.S a w = ((2 * n : ℤ) : ℝ) := by
  obtain ⟨j, rfl⟩ := mem_range_root_of_mem_relativeRoots (T := T_ℓ) t_ℓ
    (ChevalleyOrigin.isRootDatumOf_transport P) hχ
  rw [torusTransportRootDatum_root] at hχres hzero
  let Z : Set (WithTop ℝ) := {q | ∃ n : ℤ, q = (((4 * n : ℤ) : ℝ) : WithTop ℝ)}
  obtain ⟨n, hn⟩ := ChevalleyOrigin.origin_val_mem P vℓ hv hG hT ht D C hω H hH Z hZ j hX hXH hX1
  rw [← hw, RootFunctionFamily.vadd_apply, hn,
    eval_scalarExtensionDirection_of_restrict s B.isMaximalSplitTorus.isSplitSubtorus.1 a _ m hχres,
    ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hzero
  rcases hm with rfl | rfl
  · refine ⟨-2 * n, ?_⟩
    push_cast at hzero ⊢
    linarith
  · refine ⟨-n, ?_⟩
    push_cast at hzero ⊢
    linarith

set_option maxHeartbeats 800000 in
private theorem special_of_integral_translation
    (hqs : IsQuasiSplit G) (ht₀ : IsMaximalTorus P.inclusion)
    (hs : CommGroupScheme.groupHom s ≫ P.inclusion = B.i)
    (hG : IsConnectedReductive G_ℓ) (hT : IsSplitTorus (T_ℓ).toGrp)
    (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (C : CentralizerDatum (S := T_ℓ) t_ℓ) (hω : IntegerValuation.IsOmegaCompatible vℓ D C)
    (y : D.Apartment) (w : V B.S)
    (hw : scalarExtensionDirection ℓ s w +ᵥ (ChevalleyOrigin.origin P vℓ hv hG hT ht D).val =
      y.val)
    (hint : ∀ a : relativeRoots B.i, ∃ n : ℤ, eval B.S a w = (n : ℝ)) :
    AffineRootSystem.IsSpecialPoint D.affineRoots y := by
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  let Bℓ : IntegerValuationBuildingData vℓ G_ℓ :=
    ⟨hG, T_ℓ, t_ℓ, ht.isMaximalSplitTorus hT, D, C, hω⟩
  apply (AffineRootSystem.isSpecialPoint_iff_ker (fun _ => Bℓ.linear_ne_zero_affineRoots) y).mpr
  rintro ψ ⟨χ, hψ, -⟩
  let a : roots (T := B.S) B.i :=
    hqs.rootRestriction (L := ℓ) (S := B.S) (T := P.torus) B.i P.inclusion s
      B.isMaximalSplitTorus ht₀ hs hT ⟨χ.val, χ.property⟩
  have hres : s_ℓ ≫ (χ : characterLattice T_ℓ) = (1 : ℕ) • (a_ℓ a.val) := by
    rw [one_smul]
    exact (hqs.rootRestriction_baseChange (L := ℓ) (S := B.S) (T := P.torus)
      B.i P.inclusion s B.isMaximalSplitTorus ht₀ hs hT ⟨χ.val, χ.property⟩).symm
  obtain ⟨n, hn⟩ := hint ⟨a.val, a.property⟩
  have hpair : eval T_ℓ χ.val (scalarExtensionDirection ℓ s w) = (n : ℝ) := by
    have h := eval_scalarExtensionDirection_of_restrict (ℓ := ℓ) (S := B.S) (T := P.torus)
      s B.isMaximalSplitTorus.isSplitSubtorus.1 a.val χ.val 1 hres w
    rw [Nat.cast_one, one_mul] at h
    exact h.trans hn
  obtain ⟨j, hj⟩ := mem_range_root_of_mem_relativeRoots (T := T_ℓ) t_ℓ
    (ChevalleyOrigin.isRootDatumOf_transport P) χ.property
  obtain ⟨c, hc⟩ := IntegerValuation.exists_order_eq_int vℓ hv (-n)
  let Y : rationalPoints G_ℓ := (P.pinning.chevalleyRootCoordEquiv P.pinning.chevalleyGroup j
    (Multiplicative.ofAdd (c : ℓ)) : rationalPoints G_ℓ)
  have hY : Y ∈ rootGroupPoints (S := T_ℓ) t_ℓ χ := by
    rw [← hj, torusTransportRootDatum_root, rootGroupPoints_eq_of_torusIso P.torusIso P.inclusion_eq]
    exact (P.pinning.chevalleyRootCoordEquiv P.pinning.chevalleyGroup j
      (Multiplicative.ofAdd (c : ℓ))).property
  have hzero : y.val χ Y = 0 := by
    rw [← hw, RootFunctionFamily.vadd_apply, hpair, ← hj, torusTransportRootDatum_root]
    dsimp only [Y]
    rw [ChevalleyOrigin.origin_rootCoord, IntegerValuation.additiveOrder_unit, hc,
      ← WithTop.coe_add, Int.cast_neg, neg_add_cancel, WithTop.coe_zero]
  have hnodbl := Bℓ.two_nsmul_not_mem_split_relativeRoots ht χ.property
  refine ⟨D.affineFunctional χ y 0,
    ⟨Bℓ.affineFunctional_mem_affineRoots hnodbl y hY hzero, ?_⟩, ?_⟩
  · change D.affineFunctional χ y 0 y = 0
    simp
  · rw [KPApartmentData.affineFunctional_linear, hψ]

set_option maxHeartbeats 850000 in
include hv in
/-- A special point stays special in a splitting apartment if the nonzero scalars fixed
by a subgroup acting trivially on the upper characters have orders divisible by four. -/
theorem isSpecialPoint_scalarExtended_of_divisible_order [FiniteDimensional k ℓ] [IsGalois k ℓ]
    (hqs : IsQuasiSplit G) (ht₀ : IsMaximalTorus P.inclusion)
    (hs : CommGroupScheme.groupHom s ≫ P.inclusion = B.i)
    (hG : IsConnectedReductive G_ℓ) (hT : IsSplitTorus (T_ℓ).toGrp)
    (ht : IsMaximalTorus (T := T_ℓ) t_ℓ)
    (D : KPApartmentData (S := T_ℓ) t_ℓ (IntegerValuation.order vℓ))
    (C : CentralizerDatum (S := T_ℓ) t_ℓ) (hω : IntegerValuation.IsOmegaCompatible vℓ D C)
    (hωσ : ∀ (σ : ℓ ≃ₐ[k] ℓ) (c : ℓˣ),
      IntegerValuation.order vℓ (Units.map σ.toMonoidHom c) = IntegerValuation.order vℓ c)
    (H : Subgroup (ℓ ≃ₐ[k] ℓ))
    (hH : ∀ σ ∈ H, ∀ χ, characterLattice.galoisRepresentation k ℓ P.torus σ χ = χ)
    (hZ : ∀ c : ℓ, c ≠ 0 → (∀ σ ∈ H, σ c = c) →
      ∃ n : ℤ, IntegerValuation.additiveOrder vℓ c = (((4 * n : ℤ) : ℝ) : WithTop ℝ))
    (hderiv : AffineRootSystem.derivativeRoots B.affineRoots = Set.range (rootForm B.i))
    (e : ℕ) (he : 0 < e) (θ : B.ReducedBuilding → D.ReducedBuilding) (hθ : Function.Injective θ)
    (hExt : IsGaloisScalarExtension ℓ vℓ P.inclusion B s D e θ)
    (x : B.Apartment) (hx : AffineRootSystem.IsSpecialPoint B.affineRoots x) :
    D.IsSpecialBuildingPoint (θ (B.apartmentMap x)) := by
  obtain ⟨α, hα, hlin, hfixed⟩ := hExt.apartment
  let o := ChevalleyOrigin.origin P vℓ hv hG hT ht D
  have ho := ChevalleyOrigin.origin_galoisFixed P vℓ hv hG hT ht D hωσ
  let hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hf : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [hs]
    exact B.isMaximalSplitTorus
  have : Smooth P.torus.X.hom := ht₀.1.smooth
  have : IsAffineHom P.torus.X.hom := ht₀.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine P.torus.X.left := isAffine_of_isAffineHom P.torus.X.hom
  have hsMax := (hf.of_comp ht₀.2.1).isLargestSplitSubtorus
  obtain ⟨w, hw⟩ := KPApartmentData.exists_fixed_translation P.inclusion s hS hsMax D
    o (α x) ho (hfixed x)
  let hmax := ht.isMaximalSplitTorus hT
  let Bℓ : IntegerValuationBuildingData vℓ G_ℓ := ⟨hG, T_ℓ, t_ℓ, hmax, D, C, hω⟩
  have hint (b' : relativeRoots B.i) : ∃ n : ℤ, eval B.S b' w = (n : ℝ) := by
    obtain ⟨a, hker, u, hu, hzero⟩ := parallel_root_value_zero B hderiv x hx b'
    obtain ⟨χ, hχ, m, hm, hres, X, hX, hX1, hXH, hχzero⟩ :=
      exists_fixed_root_of_zero_value P.inclusion B s D hG hmax Bℓ.hasOppositeFactorPairs hs
        θ hθ hExt.equivariant α hα e he hlin H hH x a hu hzero
    obtain ⟨n, hn⟩ := even_eval_of_fixed_root B P s vℓ hv hG hT ht D C hω H hH hZ
      (α x) w hw a χ hχ m hm hres hX hX1 hXH hχzero
    obtain ⟨z, hz⟩ := eval_relation_of_parallel B a b' hker
    have h := hz w
    rw [hn] at h
    refine ⟨z * n, ?_⟩
    push_cast at h ⊢
    linarith
  rw [hα x]
  exact D.isSpecialBuildingPoint_apartmentMap
    (special_of_integral_translation B P s vℓ hv hqs ht₀ hs hG hT ht D C hω (α x) w hw hint)

end ChevalleySpecialness

end Langlands.Geometry.Building
