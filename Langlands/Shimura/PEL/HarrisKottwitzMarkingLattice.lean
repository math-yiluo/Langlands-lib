import Langlands.Shimura.PEL.HarrisKottwitzExtendedLattice

/-! # The primal lattice of a dual marking -/

noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

variable {R k L B S : Type*} [CommRing R] [Field k] [Field L]
  [AddCommGroup B] [Module R B] [Module k B] [AddCommGroup S] [Module L S]
  (W : Type*) [CommRing W] [Algebra W L] [Module W S] [IsScalarTower W L S]
  (f : B →+ Module.Dual L S) (Λ : Submodule R B)

/-- Vectors on which the marked reference lattice evaluates integrally. -/
def markingLattice : Submodule W S where
  carrier := {z | ∀ x ∈ Λ, f x z ∈ (algebraMap W L).range}
  zero_mem' := by
    intro x _
    rw [map_zero]
    exact Subring.zero_mem _
  add_mem' := by
    intro u v hu hv x hx
    rw [map_add]
    exact Subring.add_mem _ (hu x hx) (hv x hx)
  smul_mem' := by
    intro a u hu x hx
    rw [← IsScalarTower.algebraMap_smul L a u, map_smul]
    exact Subring.mul_mem _ ⟨a, rfl⟩ (hu x hx)

/-- Perfection and recovery for a marking with normalized polarization `H`. -/
structure MarkingLatticeSpec (H : Module.Dual L S →ₗ[L] S) : Prop where
  full : Submodule.IsLattice L (markingLattice W f Λ)
  perfect (u : Module.Dual L S) :
    (∀ z ∈ markingLattice W f Λ, u z ∈ (algebraMap W L).range) ↔ H u ∈ markingLattice W f Λ
  recover (x : B) : (∀ z ∈ markingLattice W f Λ, f x z ∈ (algebraMap W L).range) ↔ x ∈ Λ

private theorem marking_alt (φ : LinearMap.BilinForm L (Module.Dual L S))
    (hfull : Submodule.span L (Set.range f) = ⊤) (h : ∀ x, φ (f x) (f x) = 0) : φ.IsAlt := by
  have mem (x : Module.Dual L S) : x ∈ Submodule.span L (Set.range f) := by rw [hfull]; trivial
  have skew (x y : Module.Dual L S) : φ x y + φ y x = 0 := by
    refine Submodule.span_induction₂ (p := fun x y _ _ => φ x y + φ y x = 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (mem x) (mem y)
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      simpa only [map_add, LinearMap.add_apply, h, zero_add, add_zero] using h (b + a)
    · intros; simp
    · intros; simp
    · intro a b c _ _ _ ha hb
      rw [map_add, LinearMap.add_apply, map_add, add_add_add_comm, ha, hb, add_zero]
    · intro a b c _ _ _ ha hb
      rw [map_add, map_add, LinearMap.add_apply, add_add_add_comm, ha, hb, add_zero]
    · intro r a b _ _ ha
      rw [map_smul, LinearMap.smul_apply, map_smul, ← smul_add, ha, smul_zero]
    · intro r a b _ _ ha
      rw [map_smul, map_smul, LinearMap.smul_apply, ← smul_add, ha, smul_zero]
  intro x
  refine Submodule.span_induction (p := fun x _ => φ x x = 0) ?_ ?_ ?_ ?_ (mem x)
  · rintro _ ⟨a,rfl⟩; exact h a
  · simp
  · intro a b _ _ ha hb
    simpa only [map_add, LinearMap.add_apply, ha, hb, zero_add, add_zero] using skew b a
  · intro r a _ ha
    simp only [map_smul, LinearMap.smul_apply, ha, smul_zero]

private theorem marking_full (H : Module.Dual L S →ₗ[L] S) (hsur : Function.Surjective H)
    (hfg : (extendedLattice (algebraMap W L).range f Λ).FG)
    (hspan : Submodule.span L (extendedLattice (algebraMap W L).range f Λ : Set (Module.Dual L S)) = ⊤)
    (hH : ∀ u, H u ∈ markingLattice W f Λ ↔ u ∈ extendedLattice (algebraMap W L).range f Λ) :
    Submodule.IsLattice L (markingLattice W f Λ) := by
  let O := (algebraMap W L).range
  let C := extendedLattice O f Λ
  have himage : (markingLattice W f Λ : Set S) = H '' (C : Set (Module.Dual L S)) := by
    ext z
    obtain ⟨u,rfl⟩ := hsur z
    exact ⟨fun h => ⟨u, (hH u).mp h, rfl⟩, by rintro ⟨v,hv,h⟩; rw [← h]; exact (hH v).mpr hv⟩
  constructor
  · let : Algebra W O := (algebraMap W L).rangeRestrict.toAlgebra
    let : IsScalarTower W O (Module.Dual L S) := ⟨by
      intro a b x
      rw [Algebra.smul_def, mul_smul]
      exact IsScalarTower.algebraMap_smul L a (b • x)⟩
    have hC : (C.restrictScalars W).FG :=
      hfg.restrictScalars_of_surjective (algebraMap W L).rangeRestrict_surjective
    have e : markingLattice W f Λ = (C.restrictScalars W).map (H.restrictScalars W) :=
      SetLike.coe_injective himage
    rw [e]
    exact hC.map _
  · rw [himage, Submodule.span_image, show Submodule.span L (C : Set (Module.Dual L S)) = ⊤ from hspan,
      Submodule.map_top, LinearMap.range_eq_top.mpr hsur]

variable [Algebra R k] [IsScalarTower R k B] [IsDomain R] [IsFractionRing R k]
  [Submodule.IsLattice k Λ] [Module.Free R Λ] [FiniteDimensional k B]

/-- The integral evaluation test is a full lattice. Normalizing the dual
pairing to the reference form identifies it with its dual via `H`. -/
theorem markingLattice_spec (i : k →+* L)
    (hi : ∀ a, i a ∈ (algebraMap W L).range ↔ a ∈ (algebraMap R k).range)
    (hf : ∀ (a : k) x, f (a • x) = i a • f x)
    (hfull : Submodule.span L (Set.range f) = ⊤)
    (ψ : LinearMap.BilinForm k B) (hψ : ψ.Nondegenerate) (ha : ψ.IsAlt)
    (hdual : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, ψ x y ∈ (algebraMap R k).range)
    (H : Module.Dual L S →ₗ[L] S) (hsur : Function.Surjective H)
    (hcomp : ∀ x y, f x (H (f y)) = i (ψ x y)) : MarkingLatticeSpec W f Λ H := by
  let O := (algebraMap W L).range
  let C := extendedLattice O f Λ
  let φ : LinearMap.BilinForm L (Module.Dual L S) := (LinearMap.id : Module.Dual L S →ₗ[L]
    Module.Dual L S).compl₂ H
  have hint (r : R) : i (algebraMap R k r) ∈ O := (hi _).mpr ⟨r,rfl⟩
  have halt : φ.IsAlt := marking_alt f φ hfull (fun x => by
    change f x (H (f x)) = 0
    rw [hcomp, ha.self_eq_zero, map_zero])
  have hC (u) : u ∈ C ↔ ∀ v ∈ C, φ u v ∈ O :=
    extendedLattice_selfDual O f Λ i hint hf hfull ψ φ hcomp hdual hψ halt u
  have heval (z) : z ∈ markingLattice W f Λ ↔ ∀ u ∈ C, u z ∈ O := by
    refine ⟨fun hz u hu => ?_, fun hz x hx => hz _ (extendedLattice_mem O f Λ hx)⟩
    refine Submodule.span_induction (p := fun u _ => u z ∈ O) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x,hx,rfl⟩; exact hz x hx
    · exact O.zero_mem
    · exact fun _ _ _ _ h₁ h₂ => O.add_mem h₁ h₂
    · exact fun r _ _ h => O.mul_mem r.prop h
  have hH (u) : H u ∈ markingLattice W f Λ ↔ u ∈ C := by
    rw [heval, hC]
    change (∀ v ∈ C, φ v u ∈ O) ↔ _
    refine ⟨fun h v hv => ?_, fun h v hv => ?_⟩
    · rw [← halt.neg_eq v u]; exact O.neg_mem (h v hv)
    · rw [← halt.neg_eq u v]; exact O.neg_mem (h v hv)
  have htest (u : Module.Dual L S) : (∀ z ∈ markingLattice W f Λ, u z ∈ O) ↔ u ∈ C := by
    refine ⟨fun h => (hC u).mpr (fun v hv => h _ ((hH v).mpr hv)), ?_⟩
    exact fun hu z hz => (heval z).mp hz u hu
  refine ⟨marking_full W f Λ H hsur ?_ ?_ hH, fun u => (htest u).trans (hH u).symm, ?_⟩
  · exact extendedLattice_fg O f Λ i hint hf (Submodule.IsLattice.fg (A := k))
  · exact extendedLattice_span O f Λ i hf hfull Submodule.IsLattice.span_eq_top
  · intro x
    refine (htest (f x)).trans ⟨fun hx => (hdual x).mpr (fun y hy => ?_),
      fun hx => extendedLattice_mem O f Λ hx⟩
    apply (hi _).mp
    rw [← hcomp]
    exact (hC _).mp hx _ (extendedLattice_mem O f Λ hy)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
