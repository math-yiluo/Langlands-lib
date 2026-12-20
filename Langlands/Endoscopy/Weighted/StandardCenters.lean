import Langlands.Endoscopy.Weighted.PairedBases
import Langlands.Endoscopy.Weighted.PairedRealization

/-! # The centre hypotheses for ordinary root induction in the fixed metric -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard IsAddIndecomposable Langlands.GroupScheme.SplitExistence

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}

namespace CorootChamber
variable (C : CorootChamber σ M Set.univ)

/-- Base on the same datum, chosen from the full stable coroot chamber. -/
def rootBase (C : CorootChamber σ M Set.univ) : D.datum.Base := by
  classical
  let P := D.datum
  let := Fintype.ofFinite D.I
  let := P.indexNeg
  let f := C.f.comp P.Polarization
  have hg (i : D.I) : C.f (P.coroot i) ≠ 0 := C.regular i trivial
  have hf := dual_polarization_root_ne_zero P hg
  have he := baseOf_root_eq_baseOf_coroot P f C.f hf hg (dual_polarization_root_pos_iff P C.f)
  exact {
    support := (Set.toFinite (baseOf P.coroot (C.f : D.Y →+ ℤ))).toFinset
    linearIndepOn_root := by simpa [he] using P.linearIndepOn_root_baseOf' (S := ℤ) f hf
    linearIndepOn_coroot := by simpa using P.flip.linearIndepOn_root_baseOf' (S := ℤ) C.f hg
    root_mem_or_neg_mem := fun i => by
      simpa [he] using mem_or_neg_mem_closure_baseOf P.root (f : D.X →+ ℤ) i (hf i) (by simp)
    coroot_mem_or_neg_mem := fun i => by
      simpa using mem_or_neg_mem_closure_baseOf P.coroot (C.f : D.Y →+ ℤ) i (hg i) (by simp) }

private theorem mem_base (i : D.I) : i ∈ C.rootBase.support ↔
    (⟨i, Set.mem_univ i⟩ : (Set.univ : Set D.I)) ∈ C.simple := by
  change i ∈ (Set.toFinite (baseOf D.datum.coroot C.f.toAddMonoidHom)).toFinset ↔ _
  rw [Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, fun j hj k hk => hh j.val hj k.val hk⟩
  · rintro ⟨h, hh⟩
    exact ⟨h, fun j hj k hk => hh ⟨j, trivial⟩ hj ⟨k, trivial⟩ hk⟩

def rebase : BasedDatum := { D with base := C.rootBase }

theorem stable (g : Γ) : (σ g).indexEquiv '' C.rebase.simple = C.rebase.simple := by
  have aux (g : Γ) (i : D.I) (hi : i ∈ C.rebase.simple) : (σ g).indexEquiv i ∈ C.rebase.simple :=
    (C.mem_base _).mpr (C.action g ⟨⟨i, trivial⟩, (C.mem_base i).mp hi⟩).property
  apply Set.Subset.antisymm
  · rintro _ ⟨i, hi, rfl⟩
    exact aux g i hi
  · intro i hi
    refine ⟨_, aux g⁻¹ i hi, ?_⟩
    rw [map_inv]
    exact (σ g).indexEquiv.apply_symm_apply i

variable [Finite Γ]

/-- Identity comparison of the original action in a based presentation. -/
def diagonal : CommonAction (Isogeny.refl C.rebase) Γ where
  first := σ
  second := σ
  compat := fun g => ⟨C.stable g, C.stable g, fun _ => rfl, fun _ => rfl⟩

def diagonalLevi (T : Set D.I) (h : IsLevi D σ T) : LeviPair C.diagonal where
  first := T
  second := T
  levi₁ := h
  levi₂ := h
  roots := rfl
  coroots := rfl

end CorootChamber

namespace RootInduction.Cuts
variable [Finite Γ] {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {E : RootInduction ρ σ S M} (C : E.Cuts ι)

private def diagonalInterval (c : CorootChamber σ M Set.univ) (h : LeviDirections σ M)
    (hl : ∀ L, IsLevi D σ (C.roots L)) : PairedInterval (c.diagonalLevi M E.levi) ι :=
  PairedInterval.ofDirections (M := c.diagonalLevi M E.levi) h
    (fun L => c.diagonalLevi (C.roots L) (hl L))
    (by
      have aux (T : Set D.I) (ht : IsLevi D σ T) (he : T = M) :
          c.diagonalLevi T ht = c.diagonalLevi M E.levi := by subst T; rfl
      exact aux _ _ C.base) C.mono C.mono C.full C.full

/-- Fixed flats in the invariant metric imply the centre conditions of the
ordinary and induced splittings on the whole interval. -/
theorem centers_fixed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D} {G : LeviSpaces ι V}
    (h : LeviDirections σ M) (hc : E.HasChamber) (hl : ∀ L, IsLevi D σ (C.roots L))
    (he : InvariantFrame σ e) (hG : ∀ L, G.flat L = fixedFlat e σ (C.roots L)) :
    C.Centers G := by
  obtain ⟨⟨z, hz, hm⟩, y, hy, hr⟩ := h
  have hu : IsLevi D σ Set.univ := C.full ▸ hl ⊤
  obtain ⟨c⟩ := CorootChamber.of_directions (PairedChamber.levi_closed hu) (Set.subset_univ M)
    z y hz hy (fun i _ => hm i) hr
  have hd : LeviDirections σ M := ⟨⟨z, hz, hm⟩, y, hy, hr⟩
  let I := C.diagonalInterval c hd hl
  have he' : InvariantFrame (D := c.rebase) c.diagonal.first e := ⟨he.weyl, he.galois⟩
  exact C.centers_of_lattices (C.adapted hd hc hl) I.first I.first_center
    (I.realization (G := G) he' hG).complements

end RootInduction.Cuts
end Langlands.Endoscopy.Weighted
