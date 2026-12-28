import Langlands.Stabilization.Geometric.GeometricTrace
import Langlands.Stabilization.Geometric.EqualLevelVanishing

/-! # Discrete terms at fixed imaginary norm -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false

universe u v w r s z

namespace Langlands.Stabilization.Geometric

/-- Summands of the discrete expansion labelled by infinitesimal character. -/
structure DiscreteExpansion (H : Type z) (N : Type u) where
  Index : Type s
  character : Index → N
  term : Index → H → ℂ

namespace DiscreteExpansion

variable {H : Type*} {N : Type u} (D : DiscreteExpansion H N) (imNorm : N → ℝ)

def atCharacter (ν : N) (f : H) : ℂ :=
  ∑ᶠ i ∈ {i | D.character i = ν}, D.term i f

def atNorm (t : ℝ) (f : H) : ℂ :=
  ∑ᶠ i ∈ {i | imNorm (D.character i) = t}, D.term i f

def FiniteAt (f : H) : Prop :=
  ∀ t, ({i | imNorm (D.character i) = t} ∩ Function.support (fun i => D.term i f)).Finite

theorem regroup (f : H) (hf : D.FiniteAt imNorm f) (t : ℝ) :
    D.atNorm imNorm t f = ∑ᶠ ν ∈ {ν | imNorm ν = t}, D.atCharacter ν f := by
  let s := (hf t).toFinset
  have mem (i) : i ∈ s ↔ imNorm (D.character i) = t ∧ D.term i f ≠ 0 := by
    simp [s, Function.mem_support]
  have ht : ↑(s.image D.character) ⊆ {ν | imNorm ν = t} := by
    intro ν hν
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hν
    exact ((mem i).1 hi).1
  have hs : {ν | imNorm ν = t} ∩ Function.support (fun ν => D.atCharacter ν f) ⊆
      ↑(s.image D.character) := by
    rintro ν ⟨hν,hn⟩
    by_contra h
    apply hn
    apply finsum_mem_eq_zero_of_forall_eq_zero
    intro i hi
    change D.character i = ν at hi
    subst ν
    exact not_ne_iff.mp fun hne => h (Finset.mem_image.mpr ⟨i,(mem i).2 ⟨hν,hne⟩,rfl⟩)
  rw [atNorm, finsum_mem_eq_sum _ (hf t), finsum_mem_eq_sum_of_subset _ hs ht]
  change ∑ i ∈ s, D.term i f = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := D.character) (t := s.image D.character)
    (fun i hi => Finset.mem_image_of_mem _ hi)]
  refine Finset.sum_congr rfl fun ν hν => ?_
  symm
  apply finsum_mem_eq_sum_of_subset
  · rintro i ⟨hi,hne⟩
    change D.character i = ν at hi
    exact Finset.mem_filter.mpr ⟨(mem i).2 ⟨hi.symm ▸ ht hν,hne⟩,hi⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2

end DiscreteExpansion

namespace GeometricTrace

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (T : GeometricTrace A)

/-- Spectral reduction for the geometric trace and the discrete comparison
at each infinitesimal character. -/
structure DiscreteData where
  N : Type u
  imNorm : N → ℝ
  I : DiscreteExpansion.{u,s} A.T.space N
  E : DiscreteExpansion.{u,s} A.T.space N
  S : DiscreteExpansion.{u,s} A.T.space N
  finite : ∀ f ∈ A.T.adm, I.FiniteAt imNorm f ∧ E.FiniteAt imNorm f
  finiteS : A.G.toMultipleGroup.IsQuasiSplit → ∀ f ∈ A.T.adm ⊓ A.D.stablyNull,
    S.FiniteAt imNorm f
  reduction : ∀ f ∈ A.T.adm,
    HasSum (fun t => E.atNorm imNorm t f - I.atNorm imNorm t f)
      (T.endoscopic f - T.invariant f)
  reductionS : ∀ h, ∀ f ∈ A.T.adm ⊓ A.D.stablyNull,
    HasSum (fun t => S.atNorm imNorm t f) (T.residual h f)
  comparison : ∀ f ∈ A.T.adm, ∀ ν, E.atCharacter ν f = I.atCharacter ν f
  stability : A.G.toMultipleGroup.IsQuasiSplit → ∀ f ∈ A.T.adm ⊓ A.D.stablyNull,
    ∀ ν, S.atCharacter ν f = 0

namespace DiscreteData

variable {T} (B : T.DiscreteData)

theorem absolute (f : A.T.space) (hf : f ∈ A.T.adm) :
    Summable (fun t => ‖B.E.atNorm B.imNorm t f - B.I.atNorm B.imNorm t f‖) :=
  (B.reduction f hf).summable.norm

theorem absoluteS (h : A.G.toMultipleGroup.IsQuasiSplit) (f : A.T.space)
    (hf : f ∈ A.T.adm ⊓ A.D.stablyNull) :
    Summable (fun t => ‖B.S.atNorm B.imNorm t f‖) :=
  (B.reductionS h f hf).summable.norm

end DiscreteData
end GeometricTrace
end Langlands.Stabilization.Geometric
