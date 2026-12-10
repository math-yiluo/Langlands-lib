import Langlands.Representation.RealReductive.TensoringFunctor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-! # Generalized central characters of a center-finite action -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Module.End

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

private abbrev centerAction (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (z : Z) : Module.End ℂ V :=
  UniversalEnvelopingAlgebra.lift ℂ d (z : U)

private theorem commute_centerAction (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (z w : Z) :
    Commute (centerAction d z) (centerAction d w) :=
  (show Commute (z : U) (w : U) from (Subalgebra.mem_center_iff.mp w.property) z).map
    (UniversalEnvelopingAlgebra.lift ℂ d)

/-- The span of the images of one vector under the center of the enveloping algebra. -/
abbrev envelopingCenterOrbitSpan (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range fun z : Z => centerAction d z v)

private theorem mem_centerOrbit (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) :
    v ∈ envelopingCenterOrbitSpan d v :=
  Submodule.subset_span ⟨1, by simp [centerAction]⟩

private theorem mapsTo_centerOrbit (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V) (z : Z) :
    Set.MapsTo (centerAction d z) (envelopingCenterOrbitSpan d v) (envelopingCenterOrbitSpan d v) := by
  intro x hx
  change centerAction d z x ∈ envelopingCenterOrbitSpan d v
  rw [← Submodule.mem_comap]
  refine (Submodule.span_le.mpr ?_) hx
  rintro _ ⟨w, rfl⟩
  exact Submodule.subset_span ⟨z * w, by simp only [centerAction, Subalgebra.coe_mul, map_mul,
    Module.End.mul_apply]⟩

private theorem centerOrbit_eq_iSup_inf (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V)
    (hfin : FiniteDimensional ℂ (envelopingCenterOrbitSpan d v)) :
    (⨆ χ : Z → ℂ, envelopingCenterOrbitSpan d v ⊓ generalizedEigenspace d χ) =
      envelopingCenterOrbitSpan d v := by
  let W := envelopingCenterOrbitSpan d v
  let f (z : Z) : Module.End ℂ W := (centerAction d z).restrict (mapsTo_centerOrbit d v z)
  have hcomm : ∀ i j, Commute (f i) (f j) := fun i j =>
    LinearMap.restrict_commute (commute_centerAction d i j) _ _
  have htop : (⨆ χ : Z → ℂ, ⨅ z, (f z).maxGenEigenspace (χ z)) = ⊤ :=
    iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
      (fun i j _ => hcomm i j) fun z => iSup_maxGenEigenspace_eq_top (f z)
  change (⨆ χ : Z → ℂ, W ⊓ ⨅ z, (centerAction d z).maxGenEigenspace (χ z)) = W
  simp_rw [Submodule.inf_iInf_maxGenEigenspace_of_forall_mapsTo (centerAction d) W
    (mapsTo_centerOrbit d v)]
  change (⨆ χ : Z → ℂ, (⨅ z, (f z).maxGenEigenspace (χ z)).map W.subtype) = W
  rw [← Submodule.map_iSup, htop, Submodule.map_top, Submodule.range_subtype]

/-- A locally finite central action is the algebraic direct sum of its simultaneous
generalized eigenspaces. -/
theorem generalizedEigenspace_isInternal (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hfin : ∀ v : V, FiniteDimensional ℂ (envelopingCenterOrbitSpan d v)) :
    iSupIndep (generalizedEigenspace d) ∧ (⨆ χ : Z → ℂ, generalizedEigenspace d χ) = ⊤ := by
  constructor
  · exact independent_iInf_maxGenEigenspace_of_forall_mapsTo (centerAction d)
      fun z w c => mapsTo_maxGenEigenspace_of_comm (commute_centerAction d w z) c
  · refine eq_top_iff.mpr fun v _ => ?_
    have hv : v ∈ ⨆ χ : Z → ℂ, envelopingCenterOrbitSpan d v ⊓ generalizedEigenspace d χ :=
      (centerOrbit_eq_iSup_inf d v (hfin v)).symm ▸ mem_centerOrbit d v
    have hle : (⨆ χ : Z → ℂ, envelopingCenterOrbitSpan d v ⊓ generalizedEigenspace d χ) ≤
        ⨆ χ : Z → ℂ, generalizedEigenspace d χ := iSup_mono fun _ => inf_le_right
    exact hle hv

/-- The generalized eigenspace of one central element is the sum of the joint
generalized eigenspaces with the prescribed value at that element. -/
theorem maxGenEigenspace_center_eq_iSup (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hfin : ∀ v : V, FiniteDimensional ℂ (envelopingCenterOrbitSpan d v)) (z : Z) (c : ℂ) :
    (UniversalEnvelopingAlgebra.lift ℂ d (z : U)).maxGenEigenspace c =
      ⨆ (χ : Z → ℂ) (_ : χ z = c), generalizedEigenspace d χ := by
  apply le_antisymm
  · intro v hv
    have hW : envelopingCenterOrbitSpan d v ≤ (centerAction d z).maxGenEigenspace c :=
      Submodule.span_le.mpr (by
        rintro _ ⟨w, rfl⟩
        exact mapsTo_maxGenEigenspace_of_comm (commute_centerAction d z w) c hv)
    have hsum : (⨆ χ : Z → ℂ, envelopingCenterOrbitSpan d v ⊓ generalizedEigenspace d χ) ≤
        ⨆ (χ : Z → ℂ) (_ : χ z = c), generalizedEigenspace d χ := by
      refine iSup_le fun χ => ?_
      by_cases hχ : χ z = c
      · exact inf_le_right.trans <| le_iSup_of_le χ
          (le_iSup (fun _ : χ z = c => generalizedEigenspace d χ) hχ)
      · have hd : Disjoint (envelopingCenterOrbitSpan d v) (generalizedEigenspace d χ) :=
          ((centerAction d z).disjoint_genEigenspace (Ne.symm hχ) ⊤ ⊤).mono hW (iInf_le _ z)
        rw [hd.eq_bot]
        exact bot_le
    exact hsum ((centerOrbit_eq_iSup_inf d v (hfin v)).symm ▸ mem_centerOrbit d v)
  · refine iSup_le fun χ => iSup_le fun hχ => ?_
    rw [← hχ]
    exact iInf_le _ z

private theorem exists_simultaneous_eigenvector {ι W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Nontrivial W] (f : ι → Module.End ℂ W)
    (hcomm : ∀ i j, Commute (f i) (f j)) :
    ∃ x : W, x ≠ 0 ∧ ∀ i, ∃ c : ℂ, f i x = c • x := by
  let stable : Set (Submodule ℂ W) := {P | P ≠ ⊥ ∧ ∀ i, Set.MapsTo (f i) P P}
  have hstable : stable.Nonempty := ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
  obtain ⟨P, hP, hmin⟩ :=
    (measure (fun Q : Submodule ℂ W => Module.finrank ℂ Q)).wf.has_min stable hstable
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP.1
  let : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP.1
  let g (i : ι) : Module.End ℂ P := (f i).restrict (hP.2 i)
  refine ⟨x, hx0, fun i => ?_⟩
  obtain ⟨c, hc⟩ := exists_eigenvalue (g i)
  let E := (g i).eigenspace c
  have hE : E.map P.subtype ∈ stable := by
    refine ⟨?_, fun j => ?_⟩
    · intro hbot
      apply hc
      rw [← (Submodule.map_injective_of_injective P.injective_subtype).eq_iff,
        Submodule.map_bot, hbot]
    · rintro _ ⟨y, hy, rfl⟩
      have h := LinearMap.restrict_commute (hcomm i j) (hP.2 i) (hP.2 j)
      exact ⟨g j y, mapsTo_genEigenspace_of_comm h c 1 hy, rfl⟩
  have hle : E.map P.subtype ≤ P := fun _ ⟨y, _, heq⟩ => heq ▸ y.property
  have heq : E.map P.subtype = P :=
    eq_of_le_of_not_lt hle fun hlt => hmin _ hE (Submodule.finrank_lt_finrank_of_lt hlt)
  have hxE : x ∈ E.map P.subtype := heq.symm ▸ hx
  obtain ⟨y, hy, rfl⟩ := hxE
  exact ⟨c, congrArg Subtype.val (mem_eigenspace_iff.mp hy)⟩

/-- Every nonzero joint generalized eigenspace of a locally finite central action
has an algebra character as its eigenvalue function. -/
theorem exists_algHom_of_generalizedEigenspace_ne_bot (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    {χ : Z → ℂ} (hχ : generalizedEigenspace d χ ≠ ⊥)
    (hfin : ∀ v : V, FiniteDimensional ℂ (envelopingCenterOrbitSpan d v)) :
    ∃ γ : Z →ₐ[ℂ] ℂ, ∀ z, γ z = χ z := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  let W := envelopingCenterOrbitSpan d v
  let f (z : Z) : Module.End ℂ W := (centerAction d z).restrict (mapsTo_centerOrbit d v z)
  let : FiniteDimensional ℂ W := hfin v
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr fun hbot =>
    hv0 ((Submodule.mem_bot ℂ).mp (hbot ▸ mem_centerOrbit d v))
  have hW : W ≤ generalizedEigenspace d χ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    refine (Submodule.mem_iInf _).mpr fun z => ?_
    exact mapsTo_maxGenEigenspace_of_comm (commute_centerAction d z w) (χ z)
      ((Submodule.mem_iInf _).mp hv z)
  obtain ⟨x, hx0, hx⟩ := exists_simultaneous_eigenvector f fun z w =>
    LinearMap.restrict_commute (commute_centerAction d z w) _ _
  have hxV : (x : V) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have heigen (z : Z) : centerAction d z (x : V) = χ z • (x : V) := by
    obtain ⟨c, hc⟩ := hx z
    have hc' : (x : V) ∈ (centerAction d z).eigenspace c :=
      mem_eigenspace_iff.mpr (congrArg Subtype.val hc)
    have heq : c = χ z := by
      by_contra hne
      exact hxV (Submodule.disjoint_def.mp ((centerAction d z).disjoint_genEigenspace hne ⊤ ⊤)
        x (eigenspace_le_maxGenEigenspace hc') ((Submodule.mem_iInf _).mp (hW x.property) z))
    exact heq ▸ mem_eigenspace_iff.mp hc'
  refine ⟨{
    toFun := χ
    map_one' := ?_
    map_mul' := ?_
    map_zero' := ?_
    map_add' := ?_
    commutes' := ?_ }, fun _ => rfl⟩
  · apply smul_left_injective ℂ hxV
    change χ 1 • (x : V) = (1 : ℂ) • (x : V)
    rw [← heigen]
    simp [centerAction]
  · intro z w
    apply smul_left_injective ℂ hxV
    change χ (z * w) • (x : V) = (χ z * χ w) • (x : V)
    rw [← heigen]
    calc
      centerAction d (z * w) (x : V) = centerAction d z (centerAction d w (x : V)) := by
        simp [centerAction]
      _ = χ w • (χ z • (x : V)) := by rw [heigen w, map_smul, heigen z]
      _ = (χ z * χ w) • (x : V) := by rw [smul_smul, mul_comm]
  · apply smul_left_injective ℂ hxV
    change χ 0 • (x : V) = (0 : ℂ) • (x : V)
    rw [← heigen]
    simp [centerAction]
  · intro z w
    apply smul_left_injective ℂ hxV
    change χ (z + w) • (x : V) = (χ z + χ w) • (x : V)
    rw [← heigen, add_smul, ← heigen z, ← heigen w]
    simp [centerAction]
  · intro c
    apply smul_left_injective ℂ hxV
    change χ (algebraMap ℂ Z c) • (x : V) = (algebraMap ℂ ℂ c) • (x : V)
    rw [← heigen]
    simp [centerAction]

/-- If a central element separates `χ` from every other occurring central
character, its generalized eigenspace is the full `χ`-space. -/
theorem maxGenEigenspace_center_eq_generalizedEigenspace (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hfin : ∀ v : V, FiniteDimensional ℂ (envelopingCenterOrbitSpan d v)) (z : Z) (χ : Z →ₐ[ℂ] ℂ)
    (hsep : ∀ γ : Z →ₐ[ℂ] ℂ, generalizedEigenspace d γ ≠ ⊥ → γ z = χ z → γ = χ) :
    (UniversalEnvelopingAlgebra.lift ℂ d (z : U)).maxGenEigenspace (χ z) =
      generalizedEigenspace d χ := by
  refine le_antisymm ?_ (iInf_le _ z)
  rw [maxGenEigenspace_center_eq_iSup d hfin]
  refine iSup_le fun ψ => iSup_le fun hψ => ?_
  by_cases h : generalizedEigenspace d ψ = ⊥
  · exact h.le.trans bot_le
  obtain ⟨γ, hγ⟩ := exists_algHom_of_generalizedEigenspace_ne_bot d h hfin
  have heq : (γ : Z → ℂ) = ψ := funext hγ
  rw [← heq] at h ⊢
  rw [hsep γ h ((hγ z).trans hψ)]

end Langlands.RealReductive
