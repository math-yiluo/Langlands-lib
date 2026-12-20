import Langlands.Endoscopy.SU21.QuadraticConstant
import Langlands.Endoscopy.SU21.InductionProof
import Langlands.Endoscopy.SU21.GammaInductionProof
import Langlands.Endoscopy.SU21.NormSignProof

/-! # The quadratic induction constant

This module proves `QuadraticConstantStatement` (Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, arXiv:2410.13504v3, §2.7, p. 62). For a quadratic tower `E/F`
in the common closure and any system satisfying `NonabelianSystem.IsSystem`:

* induction of the trivial line from an index-two subgroup is the trivial
  character plus the sign of the quotient, by a short exact sequence of
  representations (`QuadraticInduction.ofRepresentation_induce_eq`);
* the norm sign `η`, pulled back by normalized reciprocity, is that sign
  (`QuadraticInduction.weilCharacter_sign`);
* with self-dual measures, the central ratio `towerLambda` is the central
  epsilon value of `η`, since the trivial character has central value `1`
  (`QuadraticInduction.towerLambda_eq`).
-/

noncomputable section

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.NonabelianSystem Langlands.HarmonicAnalysis
open Langlands.VirtualRepresentation

namespace Langlands.Endoscopy.SU21

universe u uG uV

namespace QuadraticInduction

open FiniteRepresentation

section IndexTwo

variable {G : Type uG} [Group G] (S : Subgroup G)
  {R : FiniteRepresentation.{0, uG, uV} ℂ S}

/-- For a trivial action, an equivariant function is invariant under left
multiplication by the subgroup. -/
theorem coind_eq_of_mul_inv_mem (hR : ∀ s v, R.representation s v = v)
    (F : Representation.coindV S.subtype R.representation) {x y : G} (hxy : x * y⁻¹ ∈ S) :
    F.1 x = F.1 y := by
  have h := (F.2 ⟨x * y⁻¹, hxy⟩ y).trans (hR _ _)
  simpa only [Subgroup.coe_subtype, inv_mul_cancel_right] using h

/-- Constant functions, as a linear map from the line into the induced space. -/
def constLinear (hR : ∀ s v, R.representation s v = v) (eR : R ≃ₗ[ℂ] ℂ) :
    ULift.{max uG uV} ℂ →ₗ[ℂ] Representation.coindV S.subtype R.representation where
  toFun c := ⟨fun _ => eR.symm c.down, fun s _ => (hR s _).symm⟩
  map_add' c d := by
    apply Subtype.ext
    funext x
    simp
  map_smul' r c := by
    apply Subtype.ext
    funext x
    exact eR.symm.map_smul r c.down

/-- Difference of the values at `1` and at `t`. -/
def diffLinear (eR : R ≃ₗ[ℂ] ℂ) (t : G) :
    Representation.coindV S.subtype R.representation →ₗ[ℂ] ULift.{max uG uV} ℂ where
  toFun F := ULift.up (eR (F.1 1) - eR (F.1 t))
  map_add' F F' := by
    apply ULift.ext
    simp only [Submodule.coe_add, Pi.add_apply, map_add, ULift.add_down]
    ring
  map_smul' r F := by
    apply ULift.ext
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, ULift.smul_down, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- Constant functions, as an intertwining map from a trivial character line. -/
def constMap (hR : ∀ s v, R.representation s v = v) (eR : R ≃ₗ[ℂ] ℂ) [S.FiniteIndex]
    (χ₁ : G →* ℂˣ) (h₁ : ∀ g, χ₁ g = 1) :
    (characterLine.{uG, max uG uV} χ₁).representation.IntertwiningMap
      (induce S R).representation :=
  { toLinearMap := constLinear S hR eR
    isIntertwining' := fun g => LinearMap.ext fun c => by
      apply Subtype.ext
      funext x
      change eR.symm (((χ₁ g : ℂ) • c : ULift.{max uG uV} ℂ).down) = eR.symm c.down
      rw [h₁ g, Units.val_one, one_smul] }

/-- The difference map intertwines the induced action with the sign character. -/
def diffMap (eR : R ≃ₗ[ℂ] ℂ) [S.FiniteIndex] (hS : S.index = 2)
    (hR : ∀ s v, R.representation s v = v) {t : G} (ht : t ∉ S)
    (χ : G →* ℂˣ) (hχS : ∀ g ∈ S, χ g = 1) (hχn : ∀ g ∉ S, χ g = -1) :
    (induce S R).representation.IntertwiningMap
      (characterLine.{uG, max uG uV} χ).representation :=
  { toLinearMap := diffLinear S eR t
    isIntertwining' := fun x => LinearMap.ext fun F => by
      have hN := Subgroup.normal_of_index_eq_two hS
      apply ULift.ext
      change eR (F.1 (1 * x)) - eR (F.1 (t * x)) = (χ x : ℂ) * (eR (F.1 1) - eR (F.1 t))
      by_cases hx : x ∈ S
      · rw [hχS x hx, Units.val_one, one_mul, one_mul,
          coind_eq_of_mul_inv_mem S hR F (x := x) (y := 1) (by simpa using hx),
          coind_eq_of_mul_inv_mem S hR F (x := t * x) (y := t) (hN.conj_mem x hx t)]
      · have h1 : 1 * x * t⁻¹ ∈ S := by
          rw [one_mul, Subgroup.mul_mem_iff_of_index_two hS, inv_mem_iff]
          exact iff_of_false hx ht
        have h2 : t * x * (1 : G)⁻¹ ∈ S := by
          rw [inv_one, mul_one, Subgroup.mul_mem_iff_of_index_two hS]
          exact iff_of_false ht hx
        rw [hχn x hx, coind_eq_of_mul_inv_mem S hR F h1, coind_eq_of_mul_inv_mem S hR F h2]
        push_cast
        ring }

/-- Induction of the trivial line from a subgroup of index two is the trivial
character plus the sign character of the quotient, in the continuous exact
virtual group. The short exact sequence is: constant functions, then the
difference of the values at `1` and at an element outside the subgroup. -/
theorem ofRepresentation_induce_eq [TopologicalSpace G] [S.FiniteIndex] (hS : S.index = 2)
    (hR : ∀ s v, R.representation s v = v) (eR : R ≃ₗ[ℂ] ℂ)
    (hind : (induce S R).IsContinuous)
    (χ : G →ₜ* ℂˣ) (hχS : ∀ g ∈ S, χ g = 1) (hχn : ∀ g ∉ S, χ g = -1) :
    ExactGrothendieckGroup.ofRepresentation
        (fun A : FiniteRepresentation.{0, uG, max uG uV} ℂ G => A.IsContinuous)
        ⟨induce S R, hind⟩ =
      ExactGrothendieckGroup.characterClass.{uG, max uG uV} (1 : G →ₜ* ℂˣ) +
        ExactGrothendieckGroup.characterClass.{uG, max uG uV} χ := by
  have hne : S ≠ ⊤ := by
    intro h
    rw [h, Subgroup.index_top] at hS
    exact absurd hS (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t, t ∉ S := by
    by_contra h
    exact hne (eq_top_iff.mpr fun x _ => not_not.mp fun hx => h ⟨x, hx⟩)
  refine ExactGrothendieckGroup.ofRepresentation_shortExact _
    (A := ⟨characterLine.{uG, max uG uV} (1 : G →ₜ* ℂˣ).toMonoidHom,
      characterLine_isContinuous _⟩)
    (C := ⟨characterLine.{uG, max uG uV} χ.toMonoidHom, characterLine_isContinuous χ⟩)
    (f := constMap S hR eR _ (fun _ => rfl))
    (g := diffMap S eR hS hR ht χ.toMonoidHom hχS hχn) ⟨?_, ?_, ?_⟩
  · intro c d hcd
    have h : eR.symm c.down = eR.symm d.down :=
      congrArg (fun F : Representation.coindV S.subtype R.representation => F.1 1) hcd
    exact ULift.ext (eR.symm.injective h)
  · intro c
    classical
    refine ⟨(⟨fun x => if x ∈ S then eR.symm c.down else 0, fun s x => ?_⟩ :
      Representation.coindV S.subtype R.representation), ?_⟩
    · simp only [Subgroup.coe_subtype, Subgroup.mul_mem_cancel_left S s.2]
      split_ifs <;> simp [hR]
    · apply ULift.ext
      change eR (if (1 : G) ∈ S then eR.symm c.down else 0) -
        eR (if t ∈ S then eR.symm c.down else 0) = c.down
      simp [ht, S.one_mem]
  · ext F
    constructor
    · rintro ⟨c, rfl⟩
      apply ULift.ext
      change eR (eR.symm c.down) - eR (eR.symm c.down) = 0
      ring
    · intro hF
      have h0 : eR (F.1 1) - eR (F.1 t) = 0 := congrArg ULift.down (LinearMap.mem_ker.mp hF)
      have h1 : F.1 t = F.1 1 := eR.injective (sub_eq_zero.mp h0).symm
      refine ⟨ULift.up (eR (F.1 1)), ?_⟩
      apply Subtype.ext
      funext x
      change eR.symm (eR (F.1 1)) = F.1 x
      rw [LinearEquiv.symm_apply_apply]
      by_cases hx : x ∈ S
      · exact (coind_eq_of_mul_inv_mem S hR F (x := x) (y := 1) (by simpa using hx)).symm
      · have h2 : x * t⁻¹ ∈ S := by
          rw [Subgroup.mul_mem_iff_of_index_two hS, inv_mem_iff]
          exact iff_of_false hx ht
        rw [coind_eq_of_mul_inv_mem S hR F h2, h1]

end IndexTwo

section CommonClosure

variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p}

/-- Induction of the trivial line upstairs is the trivial character plus a sign
character `χ` of the index-two nested Weil subgroup. -/
theorem induce_trivialLine_eq (e : ReciprocityFamily K) (F E : Extension K)
    (h : F.field ≤ E.field)
    (hS : ((weilSubgroup K E).subgroupOf (weilSubgroup K F)).index = 2)
    (χ : weilSubgroup K F →ₜ* ℂˣ)
    (hχS : ∀ g ∈ (weilSubgroup K E).subgroupOf (weilSubgroup K F), χ g = 1)
    (hχn : ∀ g ∉ (weilSubgroup K E).subgroupOf (weilSubgroup K F), χ g = -1) :
    induce K F E h (trivialLine K e E) =
      ExactGrothendieckGroup.characterClass (1 : weilSubgroup K F →ₜ* ℂˣ) +
        ExactGrothendieckGroup.characterClass χ := by
  let A := continuousCharacterLine.{u, u} (weilCharacter K e E 1)
  have hA : trivialLine K e E =
      ExactGrothendieckGroup.ofRepresentation (ContinuousPredicate K E) ⟨A.val, A.property⟩ :=
    rfl
  rw [hA, induce_ofRepresentation]
  exact ofRepresentation_induce_eq _ hS (fun _ v => one_smul ℂ v) ULift.moduleEquiv _ χ hχS hχn

/-- The pulled-back norm sign is the sign character of the index-two nested Weil
subgroup. It is trivial on the smaller Weil group by the norm square of
normalized reciprocity, and nontrivial because reciprocity is surjective. -/
theorem weilCharacter_sign (e : ReciprocityFamily K) (he : NormalizedReciprocity K e)
    (F E : Extension K) (h : F.field ≤ E.field)
    (hS : ((weilSubgroup K E).subgroupOf (weilSubgroup K F)).index = 2) :
    letI : Algebra F.field E.field := (IntermediateField.inclusion h).toAlgebra
    letI := (fieldData K F).topology
    ∀ [FiniteDimensional F.field E.field] (η : FieldCharacter K F), IsNormSign E.field η →
      (∀ g ∈ (weilSubgroup K E).subgroupOf (weilSubgroup K F), weilCharacter K e F η g = 1) ∧
      (∀ g ∉ (weilSubgroup K E).subgroupOf (weilSubgroup K F),
        weilCharacter K e F η g = -1) := by
  let : Algebra F.field E.field := (IntermediateField.inclusion h).toAlgebra
  let := (fieldData K F).topology
  intro _ η hη
  have hnorm : ∀ g : weilSubgroup K F, (g : Weil.Local.localWeilGroup K) ∈ weilSubgroup K E →
      reciprocityUnits K e F g ∈ LocalClassField.normSubgroup F.field E.field := by
    intro g hg
    let w : weilSubgroup K E := ⟨g, hg⟩
    have h1 := DFunLike.congr_fun (he.1.1 F E h)
      (LocalClassField.abelianizationProjection (weilSubgroup K E) w)
    exact ⟨reciprocityUnits K e E w, h1.symm⟩
  have h1 : ∀ g ∈ (weilSubgroup K E).subgroupOf (weilSubgroup K F),
      weilCharacter K e F η g = 1 := by
    intro g hg
    exact (hη.2.2 _).2 (hnorm g (Subgroup.mem_subgroupOf.mp hg))
  refine ⟨h1, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, η a ≠ 1 := by
    by_contra hall
    exact hη.1 (ContinuousMonoidHom.ext fun a => not_not.mp fun h' => hall ⟨a, h'⟩)
  obtain ⟨y, hy⟩ : ∃ y : weilSubgroup K F, reciprocityUnits K e F y = a := by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective ((e F).symm a)
    refine ⟨x, ?_⟩
    change (e F) (QuotientGroup.mk x) = a
    rw [hx]
    exact (e F).apply_symm_apply a
  have hχy : weilCharacter K e F η y = η a := by
    rw [← hy]
    rfl
  have hyS : y ∉ (weilSubgroup K E).subgroupOf (weilSubgroup K F) := fun hyS =>
    ha (hχy ▸ h1 y hyS)
  intro g hg
  have hgy : g * y⁻¹ ∈ (weilSubgroup K E).subgroupOf (weilSubgroup K F) := by
    rw [Subgroup.mul_mem_iff_of_index_two hS, inv_mem_iff]
    exact iff_of_false hg hyS
  have hval : weilCharacter K e F η g = η a := by
    have h2 := h1 _ hgy
    rw [map_mul, map_inv, mul_inv_eq_one] at h2
    rw [h2, hχy]
  rw [hval]
  exact eq_neg_one_of_sq_eq_one (hη.2.1 a) ha

/-- With self-dual measures, the central ratio of the induced trivial class is
the central epsilon value of the norm sign. -/
theorem towerLambda_eq {e : ReciprocityFamily K} {ε : Assignment.{u,u} K}
    (hε : IsSystem K e ε) (F E : Extension K) (h : F.field ≤ E.field)
    (η : FieldCharacter K F)
    (hind : induce K F E h (trivialLine K e E) = trivialLine K e F + characterClass K e F η)
    (ψ : AdditiveCharacter K F) (dx : HaarMeasure K F) (dz : HaarMeasure K E)
    (hdx : SelfDualOn K F ψ dx) (hdz : SelfDualOn K E (traceCharacter K F E h ψ) dz) :
    towerLambda K e ε F E h ψ dx dz = quadraticLambda (fieldData K F) η ψ dx := by
  unfold towerLambda
  rw [hind, map_add, hε.2.1, Units.val_mul]
  unfold trivialLine
  rw [MonomialInduction.value_twist_characterClass hε, MonomialInduction.value_twist_characterClass hε,
    MonomialInduction.value_twist_characterClass hε,
    NormInduction.epsilon_one_half_trivial (fieldData K F) ψ dx hdx,
    NormInduction.epsilon_one_half_trivial (fieldData K E) _ dz hdz, one_mul, div_one]
  rfl

end CommonClosure

end QuadraticInduction

open QuadraticInduction in
/-- **The quadratic induction constant.** For a quadratic tower `E/F` in the
common closure and any local-constant system, induction of the trivial line is
the trivial line plus the norm sign, and with self-dual measures the central
ratio `towerLambda` is the central epsilon value of the norm sign. -/
theorem quadraticConstant {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) :
    QuadraticConstantStatement K := by
  intro e ε hε F E h
  let : Algebra F.field E.field := (IntermediateField.inclusion h).toAlgebra
  let := (fieldData K F).topology
  intro _ η hη
  have hS : ((weilSubgroup K E).subgroupOf (weilSubgroup K F)).index = 2 := by
    rw [MonomialInduction.relIndex_weilSubgroup F E h,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  obtain ⟨hχS, hχn⟩ := weilCharacter_sign e hε.1 F E h hS η hη
  have hind : induce K F E h (trivialLine K e E) = trivialLine K e F + characterClass K e F η := by
    rw [induce_trivialLine_eq e F E h hS _ hχS hχn]
    rfl
  exact ⟨hind, fun ψ dx dz hdx hdz => towerLambda_eq hε F E h η hind ψ dx dz hdx hdz⟩

end Langlands.Endoscopy.SU21
