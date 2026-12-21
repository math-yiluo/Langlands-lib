import Langlands.Endoscopy.GeometricTransfer.LocalKernel

/-! # Finite families of supported distributions and the transfer sum -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Diagram.Cuts

open GeometricTransfer Set Module
universe u v w z t s
variable {D : Diagram.{u,v,w}} {T : Type z} [TopologicalSpace T] (C : D.Cuts.{u,v,w,z,t} T)
    {S : Set T}

abbrev Family (S : Set T) := ∀ e, (C.stable (D.top e)).supported S

section
variable [Fintype D.E]

/-- The functional on elliptic tuples represented by a supported family. -/
def pack (S : Set T) : C.Family S →ₗ[ℂ] Dual ℂ D.Elliptic :=
  ∑ e, (LinearMap.proj e : D.Elliptic →ₗ[ℂ] _).dualMap.comp
    (((C.stable (D.top e)).supported S).subtype.comp (LinearMap.proj e))

theorem pack_apply (δ : C.Family S) (y : D.Elliptic) :
    C.pack S δ y = ∑ e, (δ e).val (y e) := by
  rw [pack, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

theorem pack_single [DecidableEq D.E] (δ : C.Family S) (e : D.E)
    (y : (D.stable (D.top e)).Q) :
    C.pack S δ (Pi.single e y) = (δ e).val y := by
  rw [C.pack_apply, Finset.sum_eq_single e, Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero]
  · simp

theorem pack_injective : Function.Injective (C.pack S) := by
  classical
  intro δ η h
  funext e
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  rw [← C.pack_single δ e y, ← C.pack_single η e y, h]

variable [ZeroDimensionalSpace T] [T2Space T]

theorem range_pack (hS : S.Finite) :
    LinearMap.range (C.pack S) = (C.ellAway S).dualAnnihilator := by
  apply le_antisymm
  · rintro _ ⟨δ, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    rw [C.pack_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    have h := (le_of_eq ((C.stable (D.top e)).supported_eq_annihilator hS)) (δ e).property
    rw [Submodule.mem_dualAnnihilator] at h
    exact h _ ((C.mem_ellAway _).mp hy e)
  classical
  rw [ellAway, Subspace.dualAnnihilator_iInf_eq]
  apply iSup_le
  intro e
  rw [annihilator_comap, ← (C.stable (D.top e)).supported_eq_annihilator hS]
  rintro _ ⟨φ, hφ, rfl⟩
  refine ⟨Pi.single e ⟨φ, hφ⟩, ?_⟩
  apply LinearMap.ext
  intro y
  rw [C.pack_apply, Finset.sum_eq_single e, Pi.single_eq_same]
  · rfl
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    rfl
  · simp

def familyEquiv (hS : S.Finite) : C.Family S ≃ₗ[ℂ] (C.ellAway S).dualAnnihilator :=
  (LinearEquiv.ofInjective (C.pack S) C.pack_injective).trans
    (LinearEquiv.ofEq _ _ (C.range_pack hS))

theorem familyEquiv_apply (hS : S.Finite) (δ : C.Family S) :
    (C.familyEquiv hS δ).val = C.pack S δ := rfl

/-- Induction on prescribed support, followed by insertion in the elliptic family. -/
def induce (hS : S.Finite) {i : D.Plus} (a : D.Occurrence i) :
    (C.stable i).supported S →ₗ[ℂ] C.Family S :=
  (C.familyEquiv hS).symm.toLinearMap.comp
    ((D.atPair a).dualMap.restrict (p := (C.stable i).supported S)
      (q := (C.ellAway S).dualAnnihilator) (by
        intro δ hδ
        rw [(C.stable i).supported_eq_annihilator hS, Submodule.mem_dualAnnihilator] at hδ
        rw [Submodule.mem_dualAnnihilator]
        intro y hy
        obtain ⟨V, hv, hs, hz⟩ := (C.ellAway_iff hS y).mp hy
        exact hδ (D.atPair a y) (((C.stable i).mem_away_iff hS _).mpr
          ⟨V, hv, hs, by rw [← C.atPair_project, hz, map_zero]⟩)))

theorem pack_induce (hS : S.Finite) {i : D.Plus} (a : D.Occurrence i)
    (δ : (C.stable i).supported S) :
    C.pack S (C.induce hS a δ) = (D.atPair a).dualMap δ.val := by
  rw [← C.familyEquiv_apply hS, induce, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

def induceIrrelevant (hS : S.Finite) (e : D.E) (r : D.Irrelevant e) :
    (C.auxiliary e r).supported S →ₗ[ℂ] C.Family S :=
  (C.familyEquiv hS).symm.toLinearMap.comp
    ((D.atIrrelevant e r).dualMap.restrict (p := (C.auxiliary e r).supported S)
      (q := (C.ellAway S).dualAnnihilator) (by
        intro δ hδ
        rw [(C.auxiliary e r).supported_eq_annihilator hS, Submodule.mem_dualAnnihilator] at hδ
        rw [Submodule.mem_dualAnnihilator]
        intro y hy
        exact hδ _ ((C.stable (D.top e)).away_le_comap _ hS (C.irrelevant e r)
          ((C.mem_ellAway _).mp hy e))))

theorem pack_induceIrrelevant (hS : S.Finite) (e : D.E) (r : D.Irrelevant e)
    (δ : (C.auxiliary e r).supported S) :
    C.pack S (C.induceIrrelevant hS e r δ) = (D.atIrrelevant e r).dualMap δ.val := by
  rw [← C.familyEquiv_apply hS, induceIrrelevant, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rfl

variable {X : Type s} (P : ClopenTests D.source X T) (L : D.source.Q →ₗ[ℂ] D.Elliptic)
    (hL : ∀ e, P.Respects (C.stable (D.top e)) ((LinearMap.proj e).comp L))

/-- The sum of geometric transfers in the given Haar coordinates. -/
def transferGeom (hS : S.Finite) : C.Family S →ₗ[ℂ] P.supported S :=
  P.sumTranspose (fun e => C.stable (D.top e)) (fun e => (LinearMap.proj e).comp L) hL hS

theorem transferGeom_apply (hS : S.Finite) (δ : C.Family S) :
    (C.transferGeom P L hL hS δ).val = L.dualMap (C.pack S δ) := by
  rw [transferGeom, ClopenTests.sumTranspose_apply]
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply, LinearMap.dualMap_apply, C.pack_apply]
  rfl

theorem transferGeom_surjective (hS : S.Finite) (inj : Function.Injective L) :
    Function.Surjective (C.transferGeom P L hL hS) :=
  P.sumTranspose_surjective (fun e => C.stable (D.top e))
    (fun e => (LinearMap.proj e).comp L) hL hS inj

theorem transferGeom_kernel [∀ i, Finite (D.aut i)] [Finite D.Equation]
    (hS : S.Finite) (cov : D.Covered) (image : LinearMap.range L = D.projected) :
    (LinearMap.ker (C.transferGeom P L hL hS)).map (C.pack S) =
      D.relations (fun i => (C.stable i).supported S) (fun e r => (C.auxiliary e r).supported S) := by
  rw [← C.kernel_eq_relations cov hS image, ← C.range_pack hS]
  apply le_antisymm
  · rintro _ ⟨δ, hδ, rfl⟩
    refine ⟨LinearMap.mem_ker.mpr ?_, δ, rfl⟩
    rw [← C.transferGeom_apply P L hL hS, LinearMap.mem_ker.mp hδ]
    rfl
  · rintro _ ⟨hδ, δ, rfl⟩
    exact ⟨δ, LinearMap.mem_ker.mpr (Subtype.ext
      ((C.transferGeom_apply P L hL hS δ).trans (LinearMap.mem_ker.mp hδ))), rfl⟩

end
end Langlands.Endoscopy.SimultaneousTransfer.Diagram.Cuts
