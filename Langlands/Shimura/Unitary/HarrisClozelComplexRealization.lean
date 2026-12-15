import Langlands.Representation.RealReductive.ComplexGroupGKModule
import Langlands.Representation.Archimedean.GKHilbertClosure
import Langlands.Representation.Archimedean.SmoothUnitActionDerivative

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open Langlands.Archimedean Langlands.Archimedean.DerivativeSmoothVectors
open Langlands.RealReductive.ComplexGroupGK Langlands.Shimura.ClozelRealPlace
open scoped Classical TensorProduct ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.Shimura.HarrisClozel
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem orbit_derivative {A H : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (π : Aˣ →* (H →L[ℂ] H)) {x : H}
    (hx : Langlands.Archimedean.IsSmoothVector 𝓘(ℝ, A) π x) (c : ℝ → Aˣ) (X : A)
    (hc : c 0 = 1) (hd : HasDerivAt (fun t => (c t : A)) X 0) :
    HasDerivAt (fun t => π (c t) x) (lieDerivative 𝓘(ℝ, A) π X x) 0 := by
  let F := orbitMap π x
  let f := F ∘ (unitsValueChart A).symm
  have hu : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ (unitsValueChart A).symm
      (Set.range (Units.val : Aˣ → A)) :=
    contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, A)) Units.isOpenEmbedding_val
  have hF : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, H) ∞ F := hx
  have hf : DifferentiableAt ℝ f (1 : A) :=
    ((hF.comp_contMDiffOn hu).contDiffOn.contDiffAt
      (Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨(1 : Aˣ), rfl⟩)).differentiableAt (by simp)
  have he : F = f ∘ Units.val := by funext g; simp [f]
  have hval : mfderiv 𝓘(ℝ, A) 𝓘(ℝ, A) (Units.val : Aˣ → A) (1 : Aˣ) = ContinuousLinearMap.id ℝ A :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ, A)) (x := (1 : Aˣ))
  have hdf : mfderiv 𝓘(ℝ, A) 𝓘(ℝ, H) F 1 = fderiv ℝ f 1 := by
    rw [he, mfderiv_comp (1 : Aˣ) hf.mdifferentiableAt
      ((Units.contMDiff_val (n := ∞)).mdifferentiableAt (by simp)), hval, mfderiv_eq_fderiv]
    exact ContinuousLinearMap.comp_id _
  change HasDerivAt (F ∘ c) (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, H) F 1 X) 0
  rw [hdf, he]
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by rw [hc]; rfl)

variable {n : ℕ}
set_option quotPrecheck false

/-- Evaluation at the unique coordinate of the complex matrix group. -/
def complexMatrixChart (n : ℕ) : ComplexGroup n ≃ₜ* (Matrix (Fin n) (Fin n) ℂ)ˣ where
  __ := Units.mapEquiv (show MatrixAlgebra n ≃* Matrix (Fin n) (Fin n) ℂ from
    { toFun := fun a => a ()
      invFun := fun a _ => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl })
  continuous_toFun := Units.continuous_iff.mpr ⟨(continuous_apply ()).comp Units.continuous_val,
    (continuous_apply ()).comp Units.continuous_coe_inv⟩
  continuous_invFun := Units.continuous_iff.mpr ⟨continuous_pi fun _ => Units.continuous_val,
    continuous_pi fun _ => Units.continuous_coe_inv⟩

private abbrev matrixUnitsManifold (A : Type) [NormedRing A] [CompleteSpace A] :
    ChartedSpace A Aˣ := inferInstance

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup V] [Module ℂ V]
  {κ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
  {d : (ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) →ₗ⁅ℂ⁆ Module.End ℂ V}
  {π : (Matrix (Fin n) (Fin n) ℂ)ˣ →* (H →L[ℂ] H)} {j : V →ₗ[ℂ] H}
  (h : @IsGKHilbertRealization (Matrix (Fin n) (Fin n) ℂ) _ _ _ _ _
    (matrixUnitsManifold (Matrix (Fin n) (Fin n) ℂ)) _ _ _
    (Unitary.toUnits : Matrix.unitaryGroup (Fin n) ℂ →* (Matrix (Fin n) (Fin n) ℂ)ˣ) _ _ _ κ d _ _ _ π j)

local notation "π'" => π.comp (complexMatrixChart n).toMonoidHom

include h in
omit [CompleteSpace H] in
theorem complexFinite_eq_range : (complexFinite n π').toSubmodule = LinearMap.range j := by
  ext x
  rw [h.2.2.2.2.2.2.1 x]
  have he : Set.range (fun k : (compactInvolution n).unitary => π' k.val x) =
      Set.range (fun k : Matrix.unitaryGroup (Fin n) ℂ => π (Unitary.toUnits k) x) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨a, rfl⟩ := toCompact_surjective k
      exact ⟨a, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨toCompact k, rfl⟩
  exact congrArg (fun s : Set H => Module.Finite ℂ (Submodule.span ℂ s)) he |>.to_iff

/-- The algebraic realization identifies the abstract module with the compact-finite vectors. -/
def complexRealizationEquiv : V ≃ₗ[ℂ] (complexFinite n π').toSubmodule :=
  (LinearEquiv.ofInjective j h.2.2.2.2.1).trans (LinearEquiv.ofEq _ _ (complexFinite_eq_range h).symm)

/-- A unitary Hilbert realization in the one-coordinate model for the complex group. -/
def complexRealization : ComplexGroupRepresentation n where
  Space := H
  action := π'
  continuous_action := h.1.comp (((complexMatrixChart n).continuous.comp continuous_fst).prodMk
    continuous_snd)
  unitary := fun g => h.2.2.1 (complexMatrixChart n g)
  irreducible := by
    refine ⟨h.2.1.1, fun W hw hi => h.2.1.2 W hw fun g x hx => ?_⟩
    obtain ⟨a, rfl⟩ := (complexMatrixChart n).surjective g
    exact hi a x hx
  lie := ((complexRealizationEquiv h).conjAlgEquiv ℂ).toAlgHom.toLieHom.comp
    (d.comp (lieEquiv n).symm.toLieHom)
  differentiates := by
    intro c X hc x
    let S := complexRealizationEquiv h
    obtain ⟨v, rfl⟩ := S.surjective x
    let M := Matrix (Fin n) (Fin n) ℂ
    let ofEntries : (Fin n → Fin n → ℂ) →L[ℝ] M :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.of, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hEntries : HasDerivAt (fun t => Matrix.of.symm ((c t).val ()))
        (Matrix.of.symm (X ())) 0 :=
      hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun k => hc.2 i k
    have hd : HasDerivAt (fun t => ((complexMatrixChart n (c t) : Mˣ) : M)) (X ()) 0 :=
      ofEntries.hasFDerivAt.comp_hasDerivAt 0 hEntries
    have hs := h.2.2.2.2.2.2.2.2
    have hl : lieEquiv n ((1 : ℂ) ⊗ₜ[ℝ] X ()) = complexification X := by
      rw [lieEquiv_tmul, one_smul]
    change HasDerivAt (fun t => π (complexMatrixChart n (c t)) (j v))
      (j (d ((lieEquiv n).symm (complexification X)) (S.symm (S v)))) 0
    rw [← hl, LieEquiv.symm_apply_apply, S.symm_apply_apply, hs.2]
    exact orbit_derivative π (hs.1 v) (fun t => complexMatrixChart n (c t)) (X ())
      (by rw [hc.1, map_one]) hd

/-- The identification intertwines the compact actions. -/
theorem complexRealizationEquiv_compact (k : Matrix.unitaryGroup (Fin n) ℂ) (v : V) :
    complexRealizationEquiv h (κ k v) = kRep (complexRealization h) k (complexRealizationEquiv h v) :=
  Subtype.ext (h.2.2.2.2.2.2.2.1 k v)

/-- The identification intertwines the complexified infinitesimal actions. -/
theorem complexRealizationEquiv_lie (X : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ) (v : V) :
    complexRealizationEquiv h (d X v) = gkLie (complexRealization h) X (complexRealizationEquiv h v) := by
  let S := complexRealizationEquiv h
  change S (d X v) = S (d ((lieEquiv n).symm (lieEquiv n X)) (S.symm (S v)))
  rw [LieEquiv.symm_apply_apply, S.symm_apply_apply]

end Langlands.Shimura.HarrisClozel
