import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCenterOrthogonalNilpotent
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupNilpotentOrbitalHomogeneity

/-! # Nilpotent annihilation by subgroup homogeneity on the trace complement -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Module QuotientIntegration RegularOrbitalDensityReduction

universe u v

section Homogeneity

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]

local notation "V" => centerOrthogonal F A
local notation "Zc" => centerSubmodule F A

private theorem exists_subgroup_homogeneity_degree
    (hHom : LieAlgebraSubgroupNilpotentOrbitalHomogeneityStatement.{u, v})
    [MeasurableSpace Aˣ] [BorelSpace Aˣ] {Γ : Subgroup Aˣ} [Γ.Normal] [Γ.FiniteIndex]
    (hΓ : IsOpen (Γ : Set Aˣ)) (hA : Subalgebra.center F A ≠ ⊤)
    (α : SchwartzBruhat Zc) {R : Distribution A} (hR : R ∈ subgroupNilpotentOrbitals Γ) :
    ∃ d : ℕ, d < finrank F V ∧
      ∀ (t : Fˣ) (β : SchwartzBruhat V),
        (R.comp (extendTest α)) (scalarDilation ((t ^ Γ.index) ^ 2) β) =
          ((distribHaarChar F (t ^ Γ.index) : ℝ) : ℂ) ^ d * (R.comp (extendTest α)) β := by
  obtain ⟨N, hN, _, _, μG, _, μH, _, _, ν, hcompat, hconv, rfl⟩ := hR
  refine ⟨finrank F A - finrank F (Subalgebra.centralizer F ({N} : Set A)), ?_, ?_⟩
  · have h1 := finrank_center_lt_finrank_centralizer hA hN
    have h2 := Submodule.finrank_add_eq_of_isCompl
      (isCompl_center_centerOrthogonal (F := F) (A := A))
    have h3 : finrank F (Subalgebra.centralizer F ({N} : Set A)) ≤ finrank F A :=
      Submodule.finrank_le (Subalgebra.centralizer F ({N} : Set A)).toSubmodule
    have h4 : finrank F (Subalgebra.center F A) = finrank F (Subalgebra.center F A).toSubmodule := rfl
    omega
  · intro t β
    have h := hHom F A Γ hΓ N hN μG μH ν hcompat hconv t (extendTest α β)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h]
    refine orbitalDistribution_congr (ν.restrict (subgroupOrbitCell (conjugationCentralizer N) Γ))
      (fun f => (hconv f).restrict) ?_
    intro g
    have hmem : ((g⁻¹ : Aˣ) : A) * N * (g : A) ∈ V := by
      apply mem_centerOrthogonal_of_isNilpotent
      apply isNilpotent_of_mem_conjugationSaturation hN
      exact mem_conjugationSaturation_iff.2 ⟨g⁻¹, N, rfl, by rw [inv_inv]⟩
    let Y : V := ⟨_, hmem⟩
    change (extendTest α (scalarDilation ((t ^ Γ.index) ^ 2) β)) (Y : A) =
      scalarDilation ((t ^ Γ.index) ^ 2) (extendTest α β) (Y : A)
    rw [scalarDilation_extendTest, extendTest_apply_coe, extendTest_apply_coe,
      scalarDilation_apply, scalarDilation_apply, smul_zero]

variable [MeasurableSpace (centerOrthogonal F A)] [BorelSpace (centerOrthogonal F A)]

/-- A restriction of the Fourier transform that lies in the span of restrictions of
homogeneous distributions of degrees below `dim V` must vanish on the test subspace. -/
private theorem fourier_apply_eq_zero_of_mem_span
    (q : Fˣ →* Fˣ) (t : Fˣ) (ht : 1 < (distribHaarChar F (q t) : ℝ))
    (C : Submodule ℂ (SchwartzBruhat V))
    (hC : ∀ s : Fˣ, ∀ δ ∈ C, scalarDilation s δ ∈ C)
    (ψ : UnitaryAdditiveCharacter F) (μV : AdditiveHaarMeasure V)
    {G : Set (Distribution V)}
    (hG : ∀ S ∈ G, ∃ d : ℕ, d < finrank F V ∧
      ∀ (s : Fˣ) (δ : SchwartzBruhat V),
        S (scalarDilation ((q s) ^ 2) δ) = ((distribHaarChar F (q s) : ℝ) : ℂ) ^ d * S δ)
    {R : Distribution V} (hR : R ∈ G)
    (hMem : C.subtype.dualMap (R.comp (centerOrthogonalFourier ψ μV)) ∈
      Submodule.span ℂ (C.subtype.dualMap '' G)) (δ : C) :
    R (centerOrthogonalFourier ψ μV δ.1) = 0 := by
  classical
  let Fv := centerOrthogonalFourier ψ μV
  let ρ := C.subtype.dualMap
  obtain ⟨n, c, w, hw⟩ := Submodule.mem_span_set'.1 hMem
  choose S hS hSw using fun i => (w i).2
  choose e he hhom using fun i => hG (S i) (hS i)
  obtain ⟨d, hd, hhomd⟩ := hG R hR
  set nV := finrank F V
  refine eq_zero_of_forall_scaling (x := (distribHaarChar F (q t) : ℝ)) ht
    (n := 2 * nV) (d := d) (e := e) (c := fun i => c i * S i δ.1)
    (fun i => by have := he i; omega) fun m => ?_
  let δm : C := ⟨scalarDilation ((q (t ^ m)) ^ 2) δ.1, hC _ _ δ.2⟩
  have hev := congrArg (fun φ : Module.Dual ℂ C => φ δm) hw
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hev
  have hχ : ((distribHaarChar F (q (t ^ m)) : ℝ) : ℂ) =
      (((distribHaarChar F (q t) : ℝ) ^ m : ℝ) : ℂ) := by
    rw [map_pow q, map_pow, NNReal.coe_pow]
  have hlhs : ρ (R.comp Fv) δm =
      (((distribHaarChar F (q t) : ℝ) ^ m : ℝ) : ℂ) ^ (2 * nV) *
        ((((distribHaarChar F (q t) : ℝ) ^ m : ℝ) : ℂ)⁻¹) ^ d * R (Fv δ.1) := by
    change R (Fv (scalarDilation ((q (t ^ m)) ^ 2) δ.1)) = _
    rw [fourier_scalarDilation, map_smul, ← inv_pow, ← map_inv q, hhomd, map_inv q,
      map_inv (distribHaarChar F), NNReal.coe_inv, map_pow (distribHaarChar F), NNReal.coe_pow,
      smul_eq_mul, ← hχ]
    push_cast
    ring
  have hrhs (i : Fin n) : (w i : Module.Dual ℂ C) δm =
      (((distribHaarChar F (q t) : ℝ) ^ m : ℝ) : ℂ) ^ e i * S i δ.1 := by
    rw [← hSw i]
    change S i (scalarDilation ((q (t ^ m)) ^ 2) δ.1) = _
    rw [hhom i, hχ]
  change _ = ρ (R.comp Fv) δm at hev
  rw [hlhs] at hev
  rw [← hev]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hrhs i]
  ring

end Homogeneity

/-- In a noncommutative semisimple algebra, square-dilation homogeneity and Fourier
stability imply nilpotent annihilation on the trace complement. -/
def SubgroupCenterOrthogonalNilpotentAnnihilationStatement : Prop :=
  LieAlgebraNilpotentOrbitalConvergenceStatement.{u, v} →
    LieAlgebraSubgroupNilpotentOrbitalHomogeneityStatement.{u, v} →
      LieAlgebraSubgroupCentralNilpotentDensityStatement.{u, v} →
        ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
          [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
          Subalgebra.center F A ≠ ⊤ →
          (∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSemisimpleRing B],
            finrank F B < finrank F A → SubgroupRegularOrbitalDensityFor F (A := B)) →
          ∀ [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
            haveI := IsModuleTopology.isTopologicalRing F A
            ∀ (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
              (∀ [MeasurableSpace (centerOrthogonal F A)] [BorelSpace (centerOrthogonal F A)]
                (ψ : UnitaryAdditiveCharacter F) (μV : AdditiveHaarMeasure (centerOrthogonal F A))
                (β : SchwartzBruhat (centerOrthogonal F A)),
                CenterOrthogonalSubgroupVanishing F Γ β →
                  CenterOrthogonalSubgroupVanishing F Γ (centerOrthogonalFourier ψ μV β)) →
              ∀ R ∈ centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ,
                ∀ β, CenterOrthogonalSubgroupVanishing F Γ β → R β = 0

theorem subgroupCenterOrthogonalNilpotentAnnihilation :
    SubgroupCenterOrthogonalNilpotentAnnihilationStatement.{u, v} := by
  classical
  intro hConv hHom hCentral F _ _ _ _ _ A _ _ _ _ hA hSmall _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let : T2Space A := t2Space_of_finiteDimensional F A
  intro Γ hΓ hIndex hComm hStable R hR β hβ
  let : Γ.FiniteIndex := hIndex
  let : Γ.Normal := Subgroup.Normal.of_commutator_le _ hComm
  let V := centerOrthogonal F A
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  obtain ⟨α, hα, _⟩ := exists_centerBump (F := F) (A := A)
  obtain ⟨ψ⟩ := nonempty_unitaryAdditiveCharacter F
  let μV : AdditiveHaarMeasure V := ⟨Measure.addHaar, inferInstance, inferInstance⟩
  let Fv := centerOrthogonalFourier ψ μV
  let C := centerOrthogonalSubgroupVanishingSubmodule F Γ
  let N := centerOrthogonalSubgroupNilpotentInvariant (F := F) Γ
  let G := (fun T : Distribution A => T.comp (extendTest α)) '' subgroupNilpotentOrbitals Γ
  let ρ : Distribution V →ₗ[ℂ] Module.Dual ℂ C := C.subtype.dualMap
  let W : Submodule ℂ (Module.Dual ℂ C) := Submodule.span ℂ (ρ '' G)
  obtain ⟨hFin, hSpan⟩ := subgroupCenterOrthogonalNilpotentSpan F A (hConv F A) Γ hΓ α hα
  let : FiniteDimensional ℂ N := hFin
  have hW : N.map ρ = W := by
    change N = Submodule.span ℂ G at hSpan
    change N.map ρ = Submodule.span ℂ (ρ '' G)
    rw [hSpan, Submodule.map_span]
  have hWfin : FiniteDimensional ℂ W :=
    hW ▸ inferInstanceAs (FiniteDimensional ℂ (N.map ρ))
  have hFst : ∀ γ ∈ C, Fv γ ∈ C := fun γ hγ => hStable ψ μV γ hγ
  obtain ⟨k, hk, hinv⟩ : ∃ k : ℝ, 0 < k ∧
      ∀ (γ : SchwartzBruhat V) (Y : V), Fv (Fv γ) Y = (k : ℂ) * γ (-Y) := by
    obtain ⟨k, hk, h⟩ := exists_pos_bicharacterFourier_bicharacterFourier μV.measure
      (isSelfDualBicharacter_pairingCharacter ψ centerOrthogonalPairing_isSymm
        centerOrthogonalPairing_nondegenerate)
    exact ⟨k, hk, fun γ Y => h γ γ.2 Y⟩
  have hC (s : Fˣ) (γ : SchwartzBruhat V) (hγ : γ ∈ C) : scalarDilation s γ ∈ C :=
    CenterOrthogonalSubgroupVanishing.scalarDilation hγ s
  have hSurj (γ : SchwartzBruhat V) (hγ : γ ∈ C) : ∃ δ : C, Fv δ.1 = γ := by
    refine ⟨⟨((k : ℂ)⁻¹) • Fv (scalarDilation (-1) γ),
      C.smul_mem _ (hFst _ (hC (-1) γ hγ))⟩, ?_⟩
    ext Y
    change Fv (((k : ℂ)⁻¹) • Fv (scalarDilation (-1) γ)) Y = γ Y
    rw [map_smul, SetLike.val_smul, Pi.smul_apply, hinv, scalarDilation_apply, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_mul]
    rw [inv_neg, inv_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, neg_neg]
  obtain ⟨t, ht⟩ := exists_one_lt_distribHaarChar F
  let q : Fˣ →* Fˣ := powMonoidHom Γ.index
  have hq : 1 < (distribHaarChar F (q t) : ℝ) := by
    change 1 < (distribHaarChar F (t ^ Γ.index) : ℝ)
    rw [map_pow, NNReal.coe_pow]
    exact one_lt_pow₀ ht hIndex.index_ne_zero
  have hGen (S : Distribution V) (hS : S ∈ G) :
      ∃ d : ℕ, d < finrank F V ∧
        ∀ (s : Fˣ) (γ : SchwartzBruhat V),
          S (scalarDilation ((q s) ^ 2) γ) = ((distribHaarChar F (q s) : ℝ) : ℂ) ^ d * S γ := by
    obtain ⟨T, hT, rfl⟩ := hS
    exact exists_subgroup_homogeneity_degree hHom hΓ hA α hT
  obtain ⟨δ, hδ⟩ := hSurj β hβ
  have hRspan : R ∈ Submodule.span ℂ G := hSpan ▸ hR
  clear hR
  induction hRspan using Submodule.span_induction with
  | mem S hS =>
    have hSinv : S ∈ centerOrthogonalSubgroupInvariant (F := F) Γ := by
      obtain ⟨T, hT, rfl⟩ := hS
      exact (comp_extendTest_mem_centerOrthogonalSubgroupNilpotentInvariant hΓ hT α).1
    have hShat : S.comp Fv ∈ centerOrthogonalSubgroupInvariant (F := F) Γ := by
      intro u hu γ
      rw [LinearMap.comp_apply, LinearMap.comp_apply, fourier_pullback_centerOrthogonalConj]
      exact hSinv u hu _
    have hmem : ρ (S.comp Fv) ∈ W := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (K := ℂ) (V := C) (W := W),
        Submodule.mem_dualAnnihilator]
      intro x hx
      rw [Submodule.mem_dualCoannihilator] at hx
      change S.comp Fv x.1 = 0
      refine centerOrthogonalSubgroupInvariant_apply_eq_zero hCentral hSmall hΓ hIndex hComm hα
        hShat x.2 fun T hT => ?_
      apply hx (ρ T)
      rw [← hW]
      exact ⟨T, hT, rfl⟩
    rw [← hδ]
    exact fourier_apply_eq_zero_of_mem_span q t hq C hC ψ μV hGen hS hmem δ
  | zero => rfl
  | add S T _ _ hS hT => rw [LinearMap.add_apply, hS, hT, add_zero]
  | smul a S _ hS => rw [LinearMap.smul_apply, hS, smul_zero]

end Langlands.HarmonicAnalysis.UnitConjugation
