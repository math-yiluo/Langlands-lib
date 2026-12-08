import Langlands.Covering.KazhdanPatterson.KPExceptionalImageJacquet
import Langlands.Covering.KazhdanPatterson.KPWhittakerTranspose

/-! # Whittaker functionals on images of intertwiners at a regular character -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

attribute [-instance] NormalizedTwoCocycle.Extension.instTopologicalSpace

universe u

section Generic

variable {G : Type*} [Group G] (U : Subgroup G) (θ : U →* ℂˣ)
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G W}

/-- Pulling back equivariant functionals is linear in the intertwiner. -/
theorem functionalsComap_smul (f : ρ.IntertwiningMap τ) (a : ℂ) :
    Whittaker.functionalsComap (N := U) (θ := θ) (a • f) =
      a • Whittaker.functionalsComap (N := U) (θ := θ) f := by
  refine LinearMap.ext fun ℓ => Subtype.ext (LinearMap.ext fun v => ?_)
  change ℓ.val ((a • f) v) = a • ℓ.val (f v)
  rw [Representation.IntertwiningMap.smul_apply, map_smul]

/-- An intertwiner with a left inverse has surjective pullback on equivariant functionals. -/
theorem functionalsComap_surjective_of_leftInverse (f : ρ.IntertwiningMap τ)
    (g : τ.IntertwiningMap ρ) (h : ∀ v, g (f v) = v) :
    Function.Surjective (Whittaker.functionalsComap (N := U) (θ := θ) f) := by
  intro m
  refine ⟨Whittaker.functionalsComap (N := U) (θ := θ) g m, Subtype.ext (LinearMap.ext fun v => ?_)⟩
  change m.val (g (f v)) = m.val v
  rw [h v]

end Generic

section Regular

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

include hn in
/-- Kazhdan–Patterson, Proposition I.2.2: at a regular central character, two nonzero
intertwiners from the principal series of `P` to that of `R` are proportional. -/
theorem exists_smul_eq_of_ne_zero (P R : KPPrincipalSeriesCharacter σ D ε)
    (hreg : IsKPRegular σ P.centralCharacter) {A B : KPPrincipalSeriesIntertwiner hn P R}
    (hA : A ≠ 0) (hB : B ≠ 0) : ∃ a : ℂ, a ≠ 0 ∧ A = a • B := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  have hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hZopen : IsOpen ((Subgroup.center M : Subgroup M) : Set M) := by
    have : (Subgroup.center M).FiniteIndex := hN.isSpecialPair.finiteIndex
    refine (Subgroup.center M).isOpen_of_isClosed_of_finiteIndex ?_
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hcont : Continuous R.centralCharacter :=
    R.continuous_character.comp (continuous_inclusion R.maximal.center_le)
  obtain ⟨ω, hωc, hωres⟩ := exists_extension_isOpen_ker P.maximal.center_le
    P.maximal.isMulCommutative hZopen R.centralCharacter
    (isOpen_ker_of_continuous_complex_character _ hcont)
  have hω : ∀ a, ω ⟨_, P.maximal.center_le
      (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)⟩ = ε.val a := by
    intro a
    let za : Subgroup.center M :=
      ⟨_, leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a⟩
    have h1 := DFunLike.congr_fun hωres za
    exact h1.trans (R.coefficient a)
  let R' : KPPrincipalSeriesCharacter σ D ε := ⟨P.subgroup, P.maximal, ω, hωc, hω⟩
  have hcc : R'.centralCharacter = R.centralCharacter := hωres
  obtain ⟨e⟩ := KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hn R R' hcc.symm
  let E := SmoothRep.hom e.hom
  have hE : Function.Injective E := SmoothRep.hom_inv_injective e.symm
  have hrank := KPPrincipalSeriesCharacter.rank_hom_principalSeries_le_one hn P R' rfl hreg
  rw [(Aubert.General.homIntertwiningEquiv _ _).rank_eq, rank_le_one_iff] at hrank
  obtain ⟨v₀, hv₀⟩ := hrank
  have hcoef : ∀ C : KPPrincipalSeriesIntertwiner hn P R, C ≠ 0 →
      ∃ a : ℂ, a ≠ 0 ∧ a • v₀ = E.comp C := by
    intro C hC
    obtain ⟨a, ha⟩ := hv₀ (E.comp C)
    refine ⟨a, ?_, ha⟩
    rintro rfl
    apply hC
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => hE ?_)
    have := congrArg (fun T => T x) ha
    simp only [zero_smul] at this
    change E (C x) = E 0
    rw [map_zero]
    exact this.symm
  obtain ⟨a, ha, hEA⟩ := hcoef A hA
  obtain ⟨b, hb, hEB⟩ := hcoef B hB
  refine ⟨a / b, div_ne_zero ha hb, ?_⟩
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => hE ?_)
  have h1 := congrArg (fun T => T x) hEA
  have h2 := congrArg (fun T => T x) hEB
  simp only [Representation.IntertwiningMap.smul_apply,
    Representation.IntertwiningMap.comp_apply] at h1 h2
  change E (A x) = E ((a / b) • B x)
  rw [map_smul, ← h1, ← h2, smul_smul, div_mul_cancel₀ a hb]

end Regular

section Whittaker

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

set_option maxHeartbeats 2000000 in
/-- Let `P` have regular central character. The Whittaker functionals on the image of a nonzero
intertwiner from the principal series of `P` to that of `Q` form a space of the same dimension as
on the image of any nonzero intertwiner between principal series of data `P₀` and `Q₀` with the
same central characters as `P` and `Q`. -/
theorem rank_kpWhittakerFunctionals_intertwinerImage_eq_of_centralCharacter
    (ψ : UnitaryAdditiveCharacter F) {P P₀ Q Q₀ : KPPrincipalSeriesCharacter σ D ε}
    (hP : P.centralCharacter = P₀.centralCharacter) (hQ : Q.centralCharacter = Q₀.centralCharacter)
    (hreg : IsKPRegular σ P.centralCharacter)
    (I : KPPrincipalSeriesIntertwiner hn P Q) (I₀ : KPPrincipalSeriesIntertwiner hn P₀ Q₀)
    (hI : I ≠ 0) (hI₀ : I₀ ≠ 0) :
    letI := D.topology
    Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
        (kpPrincipalSeriesIntertwinerImage hn I).obj.representation) =
      Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
        (kpPrincipalSeriesIntertwinerImage hn I₀).obj.representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨e₁⟩ := KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hn P P₀ hP
  obtain ⟨e₂⟩ := KPPrincipalSeriesCharacter.nonempty_principalSeries_iso hn Q Q₀ hQ
  let E₁ := SmoothRep.hom e₁.inv
  let E₂ := SmoothRep.hom e₂.hom
  let E₂' := SmoothRep.hom e₂.inv
  have hE₁ : Function.Surjective E₁ := SmoothRep.hom_inv_surjective e₁
  have hE₂ : Function.Injective E₂ := SmoothRep.hom_inv_injective e₂.symm
  have hE₂' : ∀ v, E₂' (E₂ v) = v := fun v => by
    change SmoothRep.hom (e₂.hom ≫ e₂.inv) v = v
    rw [e₂.hom_inv_id, SmoothRep.hom_id]
    rfl
  let A' : KPPrincipalSeriesIntertwiner hn P₀ Q₀ := E₂.comp (I.comp E₁)
  have hA' : A' ≠ 0 := by
    intro h0
    apply hI
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := hE₁ x
    apply hE₂
    have := congrArg (fun T => T y) h0
    change E₂ (I (E₁ y)) = 0 at this
    exact this.trans (map_zero E₂).symm
  have hreg₀ : IsKPRegular σ P₀.centralCharacter := hP ▸ hreg
  obtain ⟨a, ha, hAI⟩ := exists_smul_eq_of_ne_zero hn P₀ Q₀ hreg₀ hA' hI₀
  let Uw := kpWhittakerSubgroup σ D hn
  let θ := kpWhittakerCharacter σ D hn ψ
  have h₁ := rank_whittaker_intertwinerImage Uw θ (isLimitOfCompactSubgroups_kpWhittakerSubgroup hn)
    (kpWhittakerCharacter_isLocallyConstant hn ψ) (A := (Q.principalSeries hn).obj) I
  have h₂ := rank_whittaker_intertwinerImage Uw θ (isLimitOfCompactSubgroups_kpWhittakerSubgroup hn)
    (kpWhittakerCharacter_isLocallyConstant hn ψ) (A := (Q₀.principalSeries hn).obj) I₀
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  have hfc : Whittaker.functionalsComap (N := Uw) (θ := θ) A' =
      Whittaker.functionalsComap (N := Uw) (θ := θ) E₁ ∘ₗ
        (Whittaker.functionalsComap (N := Uw) (θ := θ) I ∘ₗ
          Whittaker.functionalsComap (N := Uw) (θ := θ) E₂) := rfl
  have hrange : LinearMap.range (Whittaker.functionalsComap (N := Uw) (θ := θ) I₀) =
      LinearMap.range (Whittaker.functionalsComap (N := Uw) (θ := θ) A') := by
    rw [hAI, functionalsComap_smul, LinearMap.range_smul _ _ ha]
  rw [hrange, hfc, LinearMap.range_comp,
    rank_map_eq (Whittaker.functionalsComap_injective Uw θ E₁ hE₁),
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (functionalsComap_surjective_of_leftInverse Uw θ E₂ E₂' hE₂'))]

end Whittaker

end Langlands.KazhdanPatterson
