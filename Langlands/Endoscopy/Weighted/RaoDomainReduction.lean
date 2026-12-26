import Langlands.BruhatTits.IntegralModels.DepthZeroInduction
import Langlands.Endoscopy.Weighted.RaoDomain
import Langlands.Endoscopy.Weighted.AdjointSliceNeighbourhoodProof
import Langlands.Endoscopy.Weighted.RaoGrading
import Langlands.Endoscopy.Weighted.RaoParabolic
import Langlands.Endoscopy.Weighted.RaoForms
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Dynamic.SmoothOverRing

/-! # The rational orbit as an open density domain, from three inputs

`raoDomain_of_inputs` derives `RaoDomainStatement` (Mœglin–Waldspurger, II.1.5) from
`RaoGradingStatement`, `RaoParabolicStatement` and `RaoFormsStatement`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified

universe t w z

/-- In a nonarchimedean local field of characteristic zero, an element with
`‖s - 1‖ < ‖4‖` is a square. -/
theorem exists_sq_of_norm_sub_one_lt {F : Type t} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (s : F) :
    letI := LocalGalois.localNormedField F
    ‖s - 1‖ < ‖(4 : F)‖ → ∃ c : F, c ^ 2 = s := by
  let := LocalGalois.localNormedField F
  intro hs
  have h4 : (4 : F) ≠ 0 := by norm_num
  set w : F := (s - 1) / 4 with hw
  have hwn : ‖w‖ < 1 := by
    rw [hw, norm_div, div_lt_one (norm_pos_iff.mpr h4)]
    exact hs
  have hwv : ValuativeRel.valuation F w < 1 := by
    have h := (LocalGalois.localNormedField_le F (1 : F) w).not
    rw [not_le, not_le, norm_one, map_one] at h
    exact h.mp hwn
  let w' : 𝒪[F] := ⟨w, hwv.le⟩
  have := Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer (F := F)
  let f : Polynomial 𝒪[F] := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C w'
  have hmonic : f.Monic := by
    simp only [f]
    monicity!
  have hroot : f.eval 0 ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
    have h0 : f.eval 0 = -w' := by simp [f]
    rw [h0, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (Valuation.integer.integers (ValuativeRel.valuation F)).isUnit_iff_valuation_eq_one]
    intro h
    have h' : ValuativeRel.valuation F (-w) = 1 := h
    rw [Valuation.map_neg] at h'
    exact hwv.ne h'
  have hder : IsUnit (f.derivative.eval 0) := by
    simp [f]
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian f hmonic 0 hroot hder
  refine ⟨1 + 2 * (a : F), ?_⟩
  have ha' : (a : F) ^ 2 + a - w = 0 := by
    have := congrArg (Subtype.val) ha
    simpa [f] using this
  have : s = 1 + 4 * w := by rw [hw]; field_simp; ring
  rw [this]
  linear_combination 4 * ha'

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie Matrix _root_.Topology
open scoped Langlands.Endoscopy.Weighted.RationalLie

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 8192 in
/-- Let `j : H ⟶ G` be a morphism of smooth affine group schemes over a nonarchimedean local
field of characteristic zero and `W` a subspace of the Lie algebra of `G` containing `X`,
stable under `H(F)`, with `W ⊆ ⁅Lie H, X⁆`, and such that `H(F)` moves `X` to `c ^ 2 • X`
for every `c ≠ 0`. Then for a linear parametrization `i` of `W`, the parameters of the points
of the `H(F)`-orbit of `X` form a neighbourhood of every parameter of `X`. -/
theorem orbit_mem_nhds {F : Type t} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [Smooth G.X.hom] [IsAffine H.X.left] [IsAffineHom H.X.hom] [Smooth H.X.hom] (j : H ⟶ G)
    (X : RationalLie.Space G) (W : Submodule F (RationalLie.Space G)) (hX : X ∈ W)
    (hW : ∀ h : rationalPoints H, ∀ w ∈ W, (rationalPoints.map j h)⁻¹ • w ∈ W)
    (hsurj : ∀ w ∈ W, ∃ z : RationalLie.Space H,
      ⁅(Lie.targetMapLinear j F z : RationalLie.Space G), X⁆ = w)
    (hsq : ∀ c : F, c ≠ 0 → ∃ h : rationalPoints H, rationalPoints.map j h • X = c ^ 2 • X)
    {α : Type} [Fintype α] (i : (α → F) →ₗ[F] RationalLie.Space G)
    (hi : LinearMap.range i = W) (x₀ : α → F) (hx₀ : i x₀ = X) :
    {x | ∃ h : rationalPoints H, rationalPoints.map j h • X = i x} ∈ 𝓝 x₀ := by
  let c := Lie.finiteCoordinates G
  let eL := Lie.coordinateEquiv c F
  let ρ := (Lie.adjointRepresentation c).restrict j
  have hcont : Continuous fun x : α → F => eL (i x) :=
    IsModuleTopology.continuous_of_linearMap (eL.toLinearMap ∘ₗ i)
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  have : FiniteDimensional F (RationalLie.Space G) := LinearEquiv.finiteDimensional eL.symm
  have : Module.Finite F C := FiniteDimensional.finiteDimensional_submodule C
  let m := Module.finrank F C
  let bC := Module.finBasis F C
  let v : Fin (m + 1) → RationalLie.Space G := Fin.cons X fun k => (bC k : RationalLie.Space G)
  let B : Matrix (Fin (Module.finrank F (RationalLie.Space G))) (Fin (m + 1)) F :=
    Matrix.of fun a k => eL (v k) a
  have hBv (t : Fin (m + 1) → F) : B *ᵥ t = eL (∑ k, t k • v k) := by
    funext a
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hsum (t : Fin (m + 1) → F) : ∑ k, t k • v k =
      t 0 • X + ∑ k : Fin m, t k.succ • (bC k : RationalLie.Space G) := by
    rw [Fin.sum_univ_succ]
    rfl
  have hCmem (t : Fin (m + 1) → F) :
      ∑ k : Fin m, t k.succ • (bC k : RationalLie.Space G) ∈ C :=
    Submodule.sum_mem _ fun k _ => C.smul_mem _ (bC k).2
  let t₀ : Fin (m + 1) → F := Fin.cons 1 0
  have hBt₀ : B *ᵥ t₀ = eL X := by
    rw [hBv, hsum]
    simp [t₀]
  have h : ∀ u : Fin (Module.finrank F (RationalLie.Space G)) → F,
      ∃ (ξ : lieKernel H F) (t' : Fin (m + 1) → F),
      ρ.tangentMatrix F ξ *ᵥ (B *ᵥ t₀) + B *ᵥ t' = u := by
    intro u
    have hu : eL.symm u ∈ W ⊔ C := by
      rw [hWC.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨w, hwW, y, hyC, hwy⟩ := Submodule.mem_sup.mp hu
    obtain ⟨z, hz⟩ := hsurj w hwW
    have hy' : ∑ k : Fin m, bC.equivFun ⟨y, hyC⟩ k • (bC k : RationalLie.Space G) = y := by
      have := congrArg Subtype.val (bC.sum_equivFun ⟨y, hyC⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
    refine ⟨Additive.toMul z, Fin.cons 0 (bC.equivFun ⟨y, hyC⟩), ?_⟩
    rw [hBt₀, hBv, hsum]
    have key := Lie.adjointKernelDifferential_mulVec c F (Lie.targetMapLinear j F z) X
    rw [MatrixRepresentation.kernelDifferential_apply] at key
    rw [MatrixRepresentation.tangentMatrix_restrict]
    change (Lie.adjointRepresentation c).tangentMatrix F
      (Additive.toMul (Lie.targetMapLinear j F z)) *ᵥ eL X + _ = u
    rw [key]
    simp only [Fin.cons_zero, Fin.cons_succ, zero_smul, zero_add, hy']
    rw [hz, ← map_add, hwy, LinearEquiv.apply_symm_apply]
  let := LocalGalois.localNormedField F
  have := LocalGalois.localNormedField_complete F
  let N : Set (Fin (m + 1) → F) := {t | ‖t 0 - 1‖ < ‖(4 : F)‖ ∧ t 0 ≠ 0}
  have hN : N ∈ 𝓝 t₀ := by
    have hc : Continuous fun t : Fin (m + 1) → F => t 0 := continuous_apply 0
    refine IsOpen.mem_nhds ?_ ?_
    · exact (isOpen_lt (hc.sub continuous_const).norm continuous_const).inter
        (isOpen_ne_fun hc continuous_const)
    · refine ⟨?_, ?_⟩ <;> simp [t₀]
  obtain ⟨U, hUo, hU₀, hU⟩ := Lie.exists_open_sliceImage_nhds ρ B t₀ h hN
  have hx₀U : eL (i x₀) ∈ U := by
    rw [hx₀, ← hBt₀]
    exact hU₀
  refine Filter.mem_of_superset ((hUo.preimage hcont).mem_nhds hx₀U) ?_
  intro x hx
  obtain ⟨g', t, ⟨ht1, ht0⟩, hgt⟩ := hU (eL (i x)) hx
  rw [MatrixRepresentation.affineAction_restrict, hBv] at hgt
  let g : rationalPoints H := (AffineWeil.sectionsCoeffEquiv F H).symm g'
  have hg : rationalPoints.map j g • (∑ k, t k • v k) = i x := by
    generalize ∑ k, t k • v k = S at hgt ⊢
    apply eL.injective
    rw [← hgt]
    have key := Lie.adjointRepresentation_affineAction c (CommAlgCat.of (CommRingCat.of F) F)
      (g' ≫ j.hom.hom) S
    change eL (GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G
      (rationalPoints.map j g)) S) = _
    rw [AffineWeil.sectionsCoeffEquiv_target, MulEquiv.apply_symm_apply]
    exact key.symm
  have hSW : ∑ k, t k • v k ∈ W := by
    have h1 := hW g (i x) (hi ▸ LinearMap.mem_range_self i x)
    rwa [← hg, inv_smul_smul] at h1
  have hzero : ∑ k : Fin m, t k.succ • (bC k : RationalLie.Space G) = 0 := by
    refine (Submodule.disjoint_def.mp hWC.disjoint) _ ?_ (hCmem t)
    have h2 := W.sub_mem hSW (W.smul_mem (t 0) hX)
    rwa [hsum, add_sub_cancel_left] at h2
  obtain ⟨s, hs⟩ := exists_sq_of_norm_sub_one_lt (t 0) ht1
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact ht0 (by rw [← hs]; ring)
  obtain ⟨h', hh'⟩ := hsq s hs0
  refine ⟨g * h', ?_⟩
  rw [map_mul, mul_smul, hh', hs, ← hg, hsum, hzero, add_zero]

/-- The filtration by weights at least `n` is decreasing in `n`. -/
theorem weightsFrom_le {F : Type t} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) {n m : ℤ}
    (h : n ≤ m) : RationalLie.weightsFrom χ m ≤ RationalLie.weightsFrom χ n := by
  unfold RationalLie.weightsFrom
  exact iSup₂_mono' fun k hk => ⟨k, h.trans hk, le_rfl⟩

/-- A vector of weight `n` lies in the step of weights at least `n`. -/
theorem mem_weightsFrom_of_mem_weightSpace {F : Type t} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) {n : ℤ} {x : RationalLie.Space G}
    (hx : x ∈ weightSpace χ (Gm.powerHom _ n)) : x ∈ RationalLie.weightsFrom χ n := by
  unfold RationalLie.weightsFrom
  exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem le_rfl hx)

/-- The adjoint action of a rational point commutes with scalars. -/
theorem rationalPoints_smul_smul_comm {F : Type t} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (g : rationalPoints G) (c : F) (x : RationalLie.Space G) : g • (c • x) = c • (g • x) :=
  map_smul (GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G g)) c x

/-- A linear automorphism preserving the range of an injective parametrization is carried
by a linear automorphism of the parameter space. -/
theorem exists_linearEquiv_comp_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {α : Type} (i : (α → F) →ₗ[F] V) (hi : Function.Injective i) (A : V ≃ₗ[F] V)
    (hA : A '' (LinearMap.range i : Set V) = LinearMap.range i) :
    ∃ T : (α → F) ≃ₗ[F] (α → F), ∀ x, i (T x) = A (i x) := by
  have h : (LinearMap.range i).map (A : V →ₗ[F] V) = LinearMap.range i :=
    SetLike.coe_injective (by rw [Submodule.map_coe]; exact hA)
  let e := LinearEquiv.ofInjective i hi
  refine ⟨e.trans (((A.submoduleMap (LinearMap.range i)).trans
    (LinearEquiv.ofEq _ _ h)).trans e.symm), fun x => ?_⟩
  simp [e]

/-- Translating parameters by a point of the parabolic preserves the orbit domain. -/
theorem image_raoDomain {F : Type t} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (X : RationalLie.Space G) {α : Type} (i : (α → F) →ₗ[F] RationalLie.Space G)
    {q : rationalPoints G} (hq : q ∈ (Dynamic.parabolic χ).rationalPoints)
    (T : (α → F) ≃ₗ[F] (α → F)) (hT : ∀ x, i (T x) = q⁻¹ • i x) :
    T '' raoDomain χ X i = raoDomain χ X i := by
  ext y
  constructor
  · rintro ⟨x, ⟨p, hp, hpx⟩, rfl⟩
    exact ⟨p * q, Subgroup.mul_mem _ hp hq, by rw [hT, ← hpx, mul_inv_rev, mul_smul]⟩
  · rintro ⟨p, hp, hpy⟩
    refine ⟨T.symm y, ⟨p * q⁻¹, Subgroup.mul_mem _ hp (Subgroup.inv_mem _ hq), ?_⟩,
      T.apply_symm_apply y⟩
    have h1 := hT (T.symm y)
    rw [T.apply_symm_apply, eq_inv_smul_iff] at h1
    rw [← h1, ← hpy, mul_inv_rev, inv_inv, mul_smul]

set_option maxHeartbeats 1600000 in
/-- The orbit domain is open once the parabolic preserves `W ∋ X`, the bracket with `X`
maps the Lie algebra of the parabolic onto `W`, and the parabolic scales `X` by every
nonzero square. -/
theorem isOpen_raoDomain {F : Type t} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [Smooth G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (Dynamic.Affine.parabolicScheme χ).X.hom]
    [Smooth (Dynamic.Affine.parabolicScheme χ).X.hom]
    (X : RationalLie.Space G) (W : Submodule F (RationalLie.Space G)) (hX : X ∈ W)
    (hW : ∀ q ∈ (Dynamic.parabolic χ).rationalPoints, ∀ w ∈ W, q • w ∈ W)
    (hsurj : ∀ w ∈ W, ∃ a ∈ LinearMap.range
      (Lie.targetMapLinear (Dynamic.Affine.parabolicHom χ) F), ⁅a, X⁆ = w)
    (hsq : ∀ c : F, c ≠ 0 →
      ∃ q ∈ (Dynamic.parabolic χ).rationalPoints, q • X = c ^ 2 • X)
    {α : Type} [Fintype α] (i : (α → F) →ₗ[F] RationalLie.Space G)
    (hi : LinearMap.range i = W) : IsOpen (raoDomain χ X i) := by
  have : IsAffine (Dynamic.Affine.parabolicScheme χ).X.left :=
    isAffine_of_isAffineHom (Dynamic.Affine.parabolicScheme χ).X.hom
  have hrange := SubgroupFunctor.rationalPoints_eq_range
    (Dynamic.Affine.isRepresentedBy_parabolicHom χ)
  have hmem : ∀ h, rationalPoints.map (Dynamic.Affine.parabolicHom χ) h ∈
      (Dynamic.parabolic χ).rationalPoints := by
    intro h
    rw [hrange]
    exact MonoidHom.mem_range.mpr ⟨h, rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨q₀, hq₀, hx₀⟩
  let i' : (α → F) →ₗ[F] RationalLie.Space G :=
    (GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G q₀)) ∘ₗ i
  have hi' : ∀ x, i' x = q₀ • i x := fun x => rfl
  have hrange' : LinearMap.range i' = W := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hi']
      exact hW q₀ hq₀ _ (hi ▸ LinearMap.mem_range_self i x)
    · intro w hw
      have h1 := hW q₀⁻¹ (Subgroup.inv_mem _ hq₀) w hw
      rw [← hi] at h1
      obtain ⟨y, hy⟩ := h1
      exact ⟨y, by rw [hi', hy, smul_inv_smul]⟩
  have key := orbit_mem_nhds (Dynamic.Affine.parabolicHom χ) X W hX
    (fun h w hw => hW _ (Subgroup.inv_mem _ (hmem h)) w hw)
    (fun w hw => by
      obtain ⟨a, ⟨z, rfl⟩, ha⟩ := hsurj w hw
      exact ⟨z, ha⟩)
    (fun c hc => by
      obtain ⟨q, hq, hqX⟩ := hsq c hc
      rw [hrange] at hq
      obtain ⟨h, rfl⟩ := hq
      exact ⟨h, hqX⟩)
    i' hrange' x₀ (by rw [hi', ← hx₀, smul_inv_smul])
  refine Filter.mem_of_superset key ?_
  rintro x ⟨h, hh⟩
  refine ⟨(rationalPoints.map (Dynamic.Affine.parabolicHom χ) h)⁻¹ * q₀,
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmem h)) hq₀, ?_⟩
  rw [hi'] at hh
  rw [mul_inv_rev, inv_inv, mul_smul, hh, inv_smul_smul]

set_option maxHeartbeats 3200000 in
/-- **MW II.1.5 from its three inputs.** The grading statement, the parabolic statement and
the forms statement together give the open density domain statement. -/
theorem raoDomain_of_inputs (hGr : RaoGradingStatement.{t}) (hPar : RaoParabolicStatement.{t})
    (hForms : RaoFormsStatement.{t, w, z, t}) : RaoDomainStatement.{t, w, z} := by
  intro F _ _ _ _ _ G _ _ _ χ X β hsymm hnd hinv hβQ hX α _ i hinj hrng O
  have : IsAffineHom (Dynamic.Affine.parabolicScheme χ).X.hom := by
    have : IsClosedImmersion (Dynamic.Affine.parabolicHom χ).hom.hom.left :=
      Dynamic.Affine.isClosedSubgroup_parabolicHom χ
    rw [← Over.w (Dynamic.Affine.parabolicHom χ).hom.hom]
    infer_instance
  have : Smooth (Dynamic.Affine.parabolicScheme χ).X.hom :=
    (dynamicSmooth_ring F G χ _ (Dynamic.Affine.parabolicHom χ)).1
      (Dynamic.Affine.isRepresentedBy_parabolicHom χ)
  have : FiniteDimensional F (RationalLie.Space G) :=
    LinearEquiv.finiteDimensional (Lie.coordinateEquiv (Lie.finiteCoordinates G) F).symm
  obtain ⟨hX2, horth, hbr, himg, -, hsq⟩ := hGr χ X β hsymm hnd hinv hX
  obtain ⟨hrange, hQ₀, hQdata⟩ := hPar χ
  have hXW : X ∈ RationalLie.weightsFrom χ 2 := mem_weightsFrom_of_mem_weightSpace χ hX2
  have hW : ∀ q ∈ (Dynamic.parabolic χ).rationalPoints, ∀ n : ℤ,
      ∀ w ∈ RationalLie.weightsFrom χ n, q • w ∈ RationalLie.weightsFrom χ n := by
    intro q hq n w hw
    exact (Set.ext_iff.mp ((hQdata ⟨q⁻¹, Subgroup.inv_mem _ hq⟩).1 n) (q • w)).mp
      ⟨w, hw, by simp⟩
  have hsq0 : ∀ c : F, c ≠ 0 →
      ∃ q ∈ (Dynamic.parabolic χ).rationalPoints, q • X = c ^ 2 • X := by
    intro c hc
    obtain ⟨q, hq, hqX⟩ := hsq c hc 0 (Submodule.zero_mem _)
    exact ⟨q, hq, by rw [hqX, add_zero]⟩
  have hsurj : ∀ w ∈ RationalLie.weightsFrom χ 2, ∃ a ∈ LinearMap.range
      (Lie.targetMapLinear (Dynamic.Affine.parabolicHom χ) F), ⁅a, X⁆ = w := by
    intro w hw
    have h1 := himg 0 (by norm_num)
    rw [zero_add] at h1
    rw [← SetLike.mem_coe, ← h1] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    refine ⟨-a, ?_, ?_⟩
    · rw [hrange]
      exact Submodule.neg_mem _ ha
    · rw [neg_lie, lie_skew]
  have hOopen : IsOpen O := isOpen_raoDomain χ X (RationalLie.weightsFrom χ 2) hXW
    (fun q hq w hw => hW q hq 2 w hw) hsurj hsq0 i hrng
  obtain ⟨x₀, hx₀⟩ : X ∈ LinearMap.range i := hrng ▸ hXW
  have hx₀O : x₀ ∈ O := ⟨1, Subgroup.one_mem _, by rw [inv_one, one_smul, hx₀]⟩
  refine ⟨hOopen, ?_, ?_⟩
  · let := LocalGalois.localNormedField F
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm F
    have hc0 : c ≠ 0 := by
      rintro rfl
      norm_num at hc
    refine ⟨c ^ 2, ?_, ?_⟩
    · rw [norm_pow]
      exact one_lt_pow₀ hc two_ne_zero
    · rintro x ⟨q, hq, hqx⟩
      obtain ⟨q', hq', hq'X⟩ := hsq0 c hc0
      refine ⟨q'⁻¹ * q, Subgroup.mul_mem _ (Subgroup.inv_mem _ hq') hq, ?_⟩
      rw [mul_inv_rev, inv_inv, mul_smul, hq'X, rationalPoints_smul_smul_comm, hqx, map_smul]
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  intro M _ _ _ _ j Y C p ξ hξ Q
  refine ⟨fun x ⟨q, hq, hqx⟩ => ⟨j q, (hξ q hq x hqx).symm⟩, ?_⟩
  have hQ : IsClosed (Q : Set M) := by
    change IsClosed ((Dynamic.parabolic χ).rationalPoints.map j.toMonoidHom : Set M)
    rw [Subgroup.coe_map]
    exact j.toHomeomorph.isClosedMap _ hQ₀
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have : LocallyCompactSpace (Dynamic.parabolic χ).rationalPoints := hQ₀.locallyCompactSpace
  have : LocallyCompactSpace Q := hQ.locallyCompactSpace
  have hQmem : ∀ q : Q, ∃ q' ∈ (Dynamic.parabolic χ).rationalPoints, j q' = q.val :=
    fun q => Subgroup.mem_map.mp q.2
  have hto : ∀ q : (Dynamic.parabolic χ).rationalPoints, j q.val ∈ Q :=
    fun q => Subgroup.mem_map_of_mem j.toMonoidHom q.2
  have hinv' : ∀ q : Q, j.symm q.val ∈ (Dynamic.parabolic χ).rationalPoints := by
    intro q
    obtain ⟨q', hq', h⟩ := hQmem q
    rw [← h, ContinuousMulEquiv.symm_apply_apply]
    exact hq'
  let e : (Dynamic.parabolic χ).rationalPoints ≃ₜ* Q :=
    { toFun := fun q => ⟨j q.val, hto q⟩
      invFun := fun q => ⟨j.symm q.val, hinv' q⟩
      left_inv := fun q => Subtype.ext (j.symm_apply_apply q.val)
      right_inv := fun q => Subtype.ext (j.apply_symm_apply q.val)
      map_mul' := fun a b => Subtype.ext (map_mul j a.val b.val)
      continuous_toFun := (j.continuous.comp continuous_subtype_val).subtype_mk hto
      continuous_invFun := (j.symm.continuous.comp continuous_subtype_val).subtype_mk hinv' }
  refine ⟨hQ, ?_⟩
  obtain ⟨P, hP0, hP1, -, hPlin⟩ := hForms C Q hQ O ξ β (RationalLie.weightsFrom χ (-1))
    (RationalLie.weightsFrom χ 0) i hsymm hnd hinv hinj
    (by rw [hrng, horth (-1)]; norm_num)
    (hrng ▸ weightsFrom_le χ (by norm_num))
    (weightsFrom_le χ (by norm_num))
    (fun a ha b hb => by simpa using hbr 0 (-1) a ha b hb)
    x₀ hx₀O
    (by rw [hx₀, himg (-1) le_rfl, horth 0]; norm_num)
    (fun q => by
      obtain ⟨q', hq', hjq⟩ := hQmem q
      obtain ⟨himgq, S, hS, hmod⟩ := hQdata ⟨q', hq'⟩
      let A : RationalLie.Space G ≃ₗ⁅F⁆ RationalLie.Space G := RationalLie.conjugation G q'⁻¹
      have hAW : ∀ n : ℤ, A '' (RationalLie.weightsFrom χ n : Set (RationalLie.Space G)) =
          RationalLie.weightsFrom χ n := fun n => himgq n
      obtain ⟨T, hT⟩ := exists_linearEquiv_comp_eq i hinj A.toLinearEquiv
        (by rw [hrng]; exact hAW 2)
      have hT' : ∀ x, i (T x) = q'⁻¹ • i x := hT
      refine ⟨A, S, T, fun a b => hβQ _ (Subgroup.inv_mem _ hq') a b, hAW (-1), hS, hT, ?_,
        image_raoDomain χ X i hq' T hT', ?_⟩
      · rw [← hmod]
        have h1 := Langlands.Aubert.General.modularCharacter_continuousMulEquiv e ⟨q', hq'⟩
        have h2 : e ⟨q', hq'⟩ = q := Subtype.ext hjq
        rw [← h2, h1]
      · rintro x ⟨r, hr, hrx⟩
        have h1 : (r * q')⁻¹ • X = i (T x) := by rw [hT', ← hrx, mul_inv_rev, mul_smul]
        rw [hξ _ (Subgroup.mul_mem _ hr hq') _ h1, hξ r hr x hrx, map_mul, C.conj_mul, hjq])
  refine ⟨P, ⟨x₀, hx₀O, hP0⟩, fun hα x => ?_, hPlin⟩
  have hx : x = x₀ := Subsingleton.elim x x₀
  subst hx
  rw [hP1 hα]
  simp [raoDensity, Set.indicator_of_mem hx₀O]

end Langlands.Endoscopy.Weighted.Unramified
