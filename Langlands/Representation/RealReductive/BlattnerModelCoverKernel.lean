import Langlands.Representation.RealReductive.CompactCartanCoverRoots
import Langlands.Representation.RealReductive.BlattnerBottomWeightProof
import Langlands.Representation.RealReductive.ConnectedCompactCartan
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.IsCompactCartanCover
open RealReductiveGroup
open private RealReductiveGroup.exists_exp_eq_of_mem_compactCartan from
  Langlands.Representation.RealReductive.ConnectedCompactCartan
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type v} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {S : RealReductiveGroup B H}

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {𝔰 : LieSubalgebra ℝ S.lieAlgebra}
  {p : H →* G} {e : 𝔰 ≃ₗ[ℝ] 𝔱} (hp : IsCompactCartanCover R S 𝔱 𝔰 p e)

/-- The restriction of the covering to the maximal compact subgroups. -/
def compactProjection (hp : IsCompactCartanCover R S 𝔱 𝔰 p e) :
    S.maximalCompact →* R.maximalCompact :=
  (p.comp S.maximalCompact.subtype).codRestrict R.maximalCompact fun k => by
    change (k : H) ∈ R.maximalCompact.comap p
    rw [hp.2.1]
    exact k.property

local notation "F" => formEquiv e

include hp in
theorem surjective_compactProjection : Function.Surjective hp.compactProjection := by
  intro k
  obtain ⟨h, hh⟩ := hp.1.surjective (k : G)
  have hm : h ∈ S.maximalCompact := by
    rw [← hp.2.1, Subgroup.mem_comap, hh]
    exact k.property
  exact ⟨⟨h, hm⟩, Subtype.ext hh⟩

variable (X : GKModule.{u,v,w} S)

theorem compactAction_exp_of_eigen {Z : S.lieAlgebra} (hZ : Z ∈ S.realKAlgebra)
    {x : X.Space} {a : ℂ} (hx : X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x = a • x) :
    X.compactAction ⟨S.exp Z, S.exp_mem_maximalCompact hZ⟩ x = Complex.exp a • x := by
  let γ := S.maximalCompactOneParameter hZ
  have hγ (s t : ℝ) : γ (s + t) = γ s * γ t := Subtype.ext (S.exp_add_smul Z s t)
  have h0 : γ 0 = 1 := (S.isPairTangent_maximalCompactOneParameter hZ).1
  have h1 : γ 1 = ⟨S.exp Z, S.exp_mem_maximalCompact hZ⟩ := Subtype.ext (by
    change S.exp ((1 : ℝ) • Z) = S.exp Z
    rw [one_smul])
  rw [← h1, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  let f (t : ℝ) := ℓ (X.compactAction (γ t) x)
  have hd (t : ℝ) : HasDerivAt f (a * f t) t := by
    have h := X.compatible.2.2.1 γ _ (S.isPairTangent_maximalCompactOneParameter hZ)
      x (ℓ ∘ₗ X.compactAction (γ t))
    rw [hx, map_smul, smul_eq_mul, ← sub_self t] at h
    refine (h.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [f, LinearMap.comp_apply]
    rw [← Module.End.mul_apply, ← map_mul, ← hγ, add_sub_cancel]
  let g (t : ℝ) := Complex.exp ((t : ℂ) * -a) * f t
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have he : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * -a))
        (Complex.exp ((t : ℂ) * -a) * (1 * -a)) t :=
      ((hasDerivAt_id t).ofReal_comp.mul_const (-a)).cexp
    convert he.mul (hd t) using 1
    ring
  have heq : g 1 = g 0 := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) 1 0
  have hh := congrArg (Complex.exp a * ·) heq
  simp only [g, f, h0, map_one, Module.End.one_apply, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, ← mul_assoc, ← Complex.exp_add,
    add_neg_cancel] at hh
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
  exact hh

include hp

theorem exists_integral_weight (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hl : R.IsHarishChandraParameter 𝔱 lam) (hr : R.IsRegularParameter 𝔱 lam)
    (hl' : S.IsHarishChandraParameter 𝔰 (F lam)) (hr' : S.IsRegularParameter 𝔰 (F lam))
    (hx : S.HasBlattnerSpectrum 𝔰 (F lam) X.lieAction) :
    ∃ b : 𝔱 →ₗ[ℝ] ℂ, R.IsAnalyticallyIntegral 𝔱 b ∧
      ∃ x : X.Space, x ≠ 0 ∧ x ∈ S.compactCartanWeightSpace X.lieAction (F b) := by
  let P := R.positiveRootsOfForm 𝔱 lam
  let C := R.compactPositiveRoots P
  let b := lam + rho P - (2 : ℝ) • rho C
  have hP := (compactCartanCharacterData R 𝔱 ht).2.2.2.1 lam hr
  have hi := R.isAnalyticallyIntegral_sub_rho_positiveRootsOfForm ht
    (compactCartanCharacterData R) (compactCartanRootNegation R) hr hl
  have hb : R.IsCompactCartanDominantIntegralWeight 𝔱 P b := by
    have h := R.isCompactCartanDominantIntegralWeight_via_identityComponent ht hP
      (fun _ h => h.2.le) hi (fun α _ hα => hr α hα.1)
    simpa only [compactCartanLowestKTypeWeight, two_nsmul, two_smul, b, C] using h
  refine ⟨b, hb.2, ?_⟩
  have hf : P.Finite := (compactCartanCharacterData R 𝔱 ht).2.2.1.subset fun _ h => h.1
  have hc : C.Finite := hf.subset fun _ h => h.1
  have h := (blattnerBottomWeight S 𝔰 hs (F lam) hl' hr' X.Space X.lieAction hx).1
  have hb' : F b = F lam + F (rho P) - (2 : ℝ) • F (rho C) := by
    simp only [b, two_smul, map_sub, map_add]
  rw [hp.positiveRootsOfForm_eq ht hs, hp.compactPositiveRoots_eq, rho_image e hf,
    rho_image e hc, ← hb'] at h
  let U := S.compactCartanHighestWeightSpace (F '' C) X.lieAction (F b)
  have hu : U ≠ ⊥ := by
    change Module.finrank ℂ U = 1 at h
    intro hu
    rw [hu] at h
    simp at h
  obtain ⟨x, hx, hn⟩ := U.ne_bot_iff.mp hu
  exact ⟨x, hn, (S.mem_compactCartanHighestWeightSpace.mp hx).1⟩

/-- A nonzero vector of a weight integral downstairs suffices for triviality
of the kernel on an irreducible module. -/
theorem kernel_fixes_of_integral_weight [ConnectedSpace H] (hs : S.IsCompactCartan 𝔰)
    (hirr : X.IsIrreducible) {b : 𝔱 →ₗ[ℝ] ℂ} (hb : R.IsAnalyticallyIntegral 𝔱 b)
    {x : X.Space} (hn : x ≠ 0) (hx : x ∈ S.compactCartanWeightSpace X.lieAction (F b))
    (k : S.maximalCompact) (hk : k ∈ hp.compactProjection.ker) : X.compactAction k = 1 := by
  have hk' : p (k : H) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hk)
  have hz : (k : H) ∈ Subgroup.center H := hp.1.ker_le_center hk'
  have hfix : X.compactAction k x = x := by
    obtain ⟨Z, hZ⟩ := RealReductiveGroup.exists_exp_eq_of_mem_compactCartan S hs
      ⟨k, S.center_le_compactCartanSubgroup 𝔰 hz⟩
    change S.exp (Z : S.lieAlgebra) = (k : H) at hZ
    obtain ⟨ξ, _, hd⟩ := hb
    have he : Complex.exp (F b Z) = 1 := by
      rw [formEquiv_apply, ← hd (e Z) 1 (by
        change (1 : G) = R.exp (e Z : R.lieAlgebra)
        rw [← hp.2.2, hZ, hk']), map_one, Units.val_one]
    have h := compactAction_exp_of_eigen X (hs.2 Z.property)
      (S.mem_compactCartanWeightSpace.mp hx Z)
    rw [he, one_smul] at h
    rwa [show (⟨S.exp (Z : S.lieAlgebra), _⟩ : S.maximalCompact) = k from Subtype.ext hZ] at h
  let W := LinearMap.ker (X.compactAction k - 1)
  have mem (y : X.Space) : y ∈ W ↔ X.compactAction k y = y := by
    simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  have hK (l : S.maximalCompact) (y : X.Space) (hy : y ∈ W) : X.compactAction l y ∈ W := by
    have hc : k * l = l * k := Subtype.ext (Subgroup.mem_center_iff.mp hz (l : H)).symm
    rw [mem, ← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply, (mem y).mp hy]
  have hL (Z : S.complexLieAlgebra) (y : X.Space) (hy : y ∈ W) : X.lieAction Z y ∈ W := by
    have ha : S.harishChandraPair.ad k Z = Z := by
      rw [harishChandraPair_ad]
      induction Z using TensorProduct.inductionOn with
      | tmul z Y =>
        rw [pairAdjoint_tmul]
        exact congrArg (fun U => z ⊗ₜ[ℝ] U) (S.adjoint_eq_self_of_mem_center hz Y)
      | add U V hu hv => rw [map_add, hu, hv]
    rw [mem, X.compatible.2.2.2, ha, (mem y).mp hy]
  rcases hirr.2 W hK hL with hw | hw
  · have hm := (mem x).mpr hfix
    rw [hw] at hm
    exact (hn (by simpa using hm)).elim
  · exact LinearMap.ext fun y => (mem y).mp (hw.symm ▸ Submodule.mem_top)

theorem kernel_fixes_blattnerModel [ConnectedSpace H]
    (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hl : R.IsHarishChandraParameter 𝔱 lam) (hr : R.IsRegularParameter 𝔱 lam)
    (hl' : S.IsHarishChandraParameter 𝔰 (F lam)) (hr' : S.IsRegularParameter 𝔰 (F lam))
    (hx : S.IsBlattnerModel 𝔰 (F lam) X) : hp.compactProjection.ker ≤ X.compactAction.ker := by
  obtain ⟨_, hb, _, hn, hw⟩ := hp.exists_integral_weight X ht hs hl hr hl' hr' hx.2.2.2.2.1
  exact fun k hk => hp.kernel_fixes_of_integral_weight X hs hx.1 hb hn hw k hk

end Langlands.RealReductive.IsCompactCartanCover
