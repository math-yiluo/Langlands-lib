import Langlands.Stabilization.Geometric.DistributionBasis
import Langlands.Stabilization.Geometric.Admissibility

/-! # Admissible geometric tests and distributions -/

noncomputable section

open Langlands.Global

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

/-- The adjoint characteristic polynomials of a point in a product of local
components, with coefficients transported to the completions. -/
def GlobalKGroup.weylTuple (G : GlobalKGroup F) (S : Finset (Place F))
    (x : G.Points S) : PolynomialTuple F S :=
  fun v => (weylPolynomial ((G.localGroup v.val).component (x.1 v)).reductive
    (x.2 v)).map (AtPlace.equiv F v.val).toRingHom

/-- Admissibility of a subset of the union of the local products. -/
def GlobalKGroup.AdmissibleSet (G : GlobalKGroup F) (S : Finset (Place F))
    (X : Set (G.Points S)) : Prop :=
  Admissible F S (G.weylTuple S '' X)

theorem Admissible.mono {C D : Set (PolynomialTuple F S)} (h : Admissible F S D)
    (hsub : C ⊆ D) : Admissible F S C :=
  ⟨h.1, fun h0 => h.2.1 (hsub h0), fun p hp => h.2.2 p (hsub hp)⟩

theorem Admissible.union {C D : Set (PolynomialTuple F S)} (hC : Admissible F S C)
    (hD : Admissible F S D) : Admissible F S (C ∪ D) :=
  ⟨hC.1, fun h0 => h0.elim hC.2.1 hD.2.1, fun p hp => hp.elim (hC.2.2 p) (hD.2.2 p)⟩

namespace GeometricTests

variable (T : GeometricTests ζ S)

theorem support_add_subset (f g : T.space) :
    T.support (f + g) ⊆ T.support f ∪ T.support g := by
  let _ := domainTopology Z S
  unfold support
  rw [← Set.image_union, ← closure_union]
  exact Set.image_mono (closure_mono (Function.support_add f.val g.val))

theorem support_smul_subset (a : ℂ) (f : T.space) :
    T.support (a • f) ⊆ T.support f := by
  let _ := domainTopology Z S
  exact Set.image_mono (closure_mono (Function.support_const_smul_subset a f.val))

/-- The subspace of tests with admissible support, `H_adm(G,S,ζ)`. -/
def adm : Submodule ℂ T.space where
  carrier := {f | G.AdmissibleSet S (T.support f)}
  zero_mem' := by
    change Admissible F S (G.weylTuple S '' T.support 0)
    have h : T.support 0 = ∅ := by
      let _ := domainTopology Z S
      change forgetHeight Z S '' closure (Function.support (0 : Z.Domain S → ℂ)) = ∅
      rw [Function.support_zero, closure_empty, Set.image_empty]
    rw [h, Set.image_empty]
    exact ⟨T.arch, id, fun _ hp => hp.elim⟩
  add_mem' := by
    intro f g hf hg
    apply Admissible.mono _ (Set.image_mono (T.support_add_subset f g))
    rw [Set.image_union]
    exact Admissible.union hf hg
  smul_mem' := by
    intro a f hf
    exact Admissible.mono hf (Set.image_mono (T.support_smul_subset a f))

end GeometricTests

namespace DistributionBasis

variable {T : GeometricTests ζ S} (D : DistributionBasis ζ S T)

/-- The semisimple classes occurring with nonzero coordinates in a transfer row. -/
def semisimplePart (δ : D.ΔE) : Set (G.Points S) :=
  ⋃ γ ∈ (D.transfer δ).support, (D.semisimple γ).val

/-- Admissibility of an invariant basis element. -/
def admissibleΓ (γ : D.Γ) : Prop :=
  G.AdmissibleSet S (D.semisimple γ).val

/-- Admissibility of an extended endoscopic basis element. -/
def admissibleΔE (δ : D.ΔE) : Prop :=
  G.AdmissibleSet S (D.semisimplePart δ)

theorem admissibleΓ_of_transfer {δ : D.ΔE} {γ : D.Γ}
    (hδ : D.admissibleΔE δ) (hγ : γ ∈ (D.transfer δ).support) : D.admissibleΓ γ :=
  Admissible.mono hδ (Set.image_mono
    (Set.subset_iUnion_of_subset γ (Set.subset_iUnion_of_subset hγ (Set.Subset.rfl))))

end DistributionBasis

end Langlands.Stabilization.Geometric
