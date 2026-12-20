import Langlands.Endoscopy.Weighted.CenterLattices
import Langlands.Endoscopy.Weighted.CorootImagesProof
import Langlands.Endoscopy.Weighted.PairedSplittingProof

/-! # Projected centre lattices on an interval of paired Levi subgroups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard RootInduction

variable {ι : Type*} [PartialOrder ι] [OrderBot ι]

namespace CenterPresentation
variable {X Y W : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup W]

private theorem sum_finite {A B C D : AddSubgroup W} (ha : A.relIndex C ≠ 0)
    (hb : B.relIndex D ≠ 0) : (A ⊔ B).relIndex (C ⊔ D) ≠ 0 := by
  let U := A ⊔ B
  have hc : U.relIndex (U ⊔ C) ≠ 0 := by
    rw [AddSubgroup.relIndex_sup_left]
    exact mt (AddSubgroup.relIndex_eq_zero_of_le_left le_sup_left) ha
  have hd : (U ⊔ C).relIndex (U ⊔ C ⊔ D) ≠ 0 := by
    rw [AddSubgroup.relIndex_sup_left]
    exact mt (AddSubgroup.relIndex_eq_zero_of_le_left (le_sup_right.trans le_sup_left)) hb
  exact mt (AddSubgroup.relIndex_eq_zero_of_le_right (sup_le (le_sup_right.trans le_sup_left)
    le_sup_right)) (AddSubgroup.relIndex_ne_zero_trans hc hd)

/-- Complementarity passes to commensurable lattices in a rational vector space. -/
theorem complements_of_commensurable [Module ℚ W] (P : CenterPresentation ι X W)
    (Q : CenterPresentation ι Y W) (hc : ∀ H, (Q.lattice H).Commensurable (P.lattice H))
    {L A B : ι} (hp : P.Complements L A B) : Q.Complements L A B := by
  constructor
  · have h : (P.lattice A ⊓ P.lattice B).relIndex (Q.lattice A ⊓ Q.lattice B) ≠ 0 :=
      AddSubgroup.relIndex_inf_ne_zero
        (mt (AddSubgroup.relIndex_eq_zero_of_le_right inf_le_left) (hc A).2.relIndex_ne_zero)
        (mt (AddSubgroup.relIndex_eq_zero_of_le_right inf_le_right) (hc B).2.relIndex_ne_zero)
    rw [disjoint_iff.mp hp.1] at h
    apply disjoint_iff.mpr
    refine bot_unique (fun x hx => ?_)
    have he : (⊥ : AddSubgroup W).relIndex (Q.lattice A ⊓ Q.lattice B) • x = 0 :=
      (⊥ : AddSubgroup W).nsmul_relIndex_mem hx
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at he
    exact he.resolve_left (Nat.cast_ne_zero.mpr h)
  · exact ⟨AddSubgroup.relIndex_ne_zero_trans
      (sum_finite (hc A).1.relIndex_ne_zero (hc B).1.relIndex_ne_zero)
      (AddSubgroup.relIndex_ne_zero_trans hp.2.relIndex_ne_zero (hc L).2.relIndex_ne_zero)⟩

end CenterPresentation

variable [OrderTop ι] {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ}

/-- Matched subgroups in the interval above a Levi pair. The adapted bases
are chosen independently for the inclusions from the bottom. -/
structure PairedInterval (M : LeviPair ρ) (ι : Type*) [PartialOrder ι] [OrderBot ι] [OrderTop ι] where
  pair : ι → LeviPair ρ
  base : pair ⊥ = M
  mono₁ : Monotone (fun L => (pair L).first)
  mono₂ : Monotone (fun L => (pair L).second)
  full₁ : (pair ⊤).first = Set.univ
  full₂ : (pair ⊤).second = Set.univ
  bases : ∀ L, Nonempty (PairedCoroots M (pair L))

namespace PairedInterval
variable (I : PairedInterval M ι)

def cuts₁ : (trivial M.levi₁).Cuts ι :=
  ⟨fun L => (I.pair L).first, I.mono₁, congrArg LeviPair.first I.base, I.full₁⟩

def cuts₂ : (trivial M.levi₂).Cuts ι :=
  ⟨fun L => (I.pair L).second, I.mono₂, congrArg LeviPair.second I.base, I.full₂⟩

def first : CenterPresentation ι A.Y (B.YQ ⧸ M.relations) :=
  .ofRoots ρ.first I.cuts₁.roots I.mono₁ (firstProjection M) fun H => by
    rw [I.cuts₁.base]
    exact (corootImages M (I.pair H) (I.bases H)).1

def second : CenterPresentation ι B.Y (B.YQ ⧸ M.relations) :=
  .ofRoots ρ.second I.cuts₂.roots I.mono₂ (secondProjection M) fun H => by
    rw [I.cuts₂.base]
    exact (corootImages M (I.pair H) (I.bases H)).2.1

theorem first_center (L : ι) : I.first.center L = I.cuts₁.Z L :=
  (original_center_eq A ρ.first (I.pair L).first).symm

theorem second_center (L : ι) : I.second.center L = I.cuts₂.Z L :=
  (original_center_eq B ρ.second (I.pair L).second).symm

theorem commensurable (L : ι) : (I.second.lattice L).Commensurable (I.first.lattice L) :=
  (corootImages M (I.pair L) (I.bases L)).2.2.1

theorem index (L : ι) : relativeIndex (I.second.lattice L) (I.first.lattice L) =
    pairedScalar M (I.pair L) := (corootImages M (I.pair L) (I.bases L)).2.2.2

theorem scalar_top : pairedScalar M (I.pair ⊤) = ρ.coefficient M :=
  pairedScalar_full M _ I.full₁ I.full₂

variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {G : LeviSpaces ι V} {G' : LeviSpaces ι V'}

/-- Compare stable splitting coefficients on the paired root data, including zero terms. -/
theorem compare (f : V →ₗᵢ[ℝ] V') (hf : ∀ H, G'.flat H = (G.flat H).map f.toLinearMap)
    (hc : ∀ L U W, G.d L U W ≠ 0 → I.first.Complements L U W) (L U W : ι) :
    G.e I.cuts₁.Z L U W * (pairedScalar M (I.pair U) : ℝ) * (pairedScalar M (I.pair W) : ℝ) =
      (pairedScalar M (I.pair L) : ℝ) * G'.e I.cuts₂.Z L U W := by
  have h := pairedSplitting G G' f hf I.first I.second I.commensurable
    (fun L U W hd => ⟨hc L U W hd, I.first.complements_of_commensurable I.second I.commensurable
      (hc L U W hd)⟩) L U W
  simpa only [funext I.first_center, funext I.second_center, I.index] using h

theorem centers₁ (ht : I.cuts₁.Adapted)
    (hc : ∀ L U W, G.d L U W ≠ 0 → I.first.Complements L U W) : I.cuts₁.Centers G :=
  I.cuts₁.centers_of_lattices ht I.first I.first_center hc

theorem centers₂ (ht : I.cuts₂.Adapted)
    (f : V →ₗᵢ[ℝ] V') (hf : ∀ H, G'.flat H = (G.flat H).map f.toLinearMap)
    (hc : ∀ L U W, G.d L U W ≠ 0 → I.first.Complements L U W) : I.cuts₂.Centers G' := by
  apply I.cuts₂.centers_of_lattices ht I.second I.second_center
  intro L U W hd
  rw [LeviSpaces.d_map G G' f hf] at hd
  exact I.first.complements_of_commensurable I.second I.commensurable (hc L U W hd)

end PairedInterval

namespace RootInduction.Cuts
open CentralProjection
variable {D : BasedDatum} {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
  (C : (trivial h).Cuts ι)

omit [Finite Γ] in
theorem admits_roots (L : ι) : C.Admits L (C.face L).roots := by
  apply StableTower.Reachable.initial
  constructor
  · change (C.Z L).relIndex (C.Z L) ≠ 0
    rw [Subgroup.relIndex_self]
    exact one_ne_zero
  · refine ⟨1, ?_⟩
    ext i
    change i ∈ C.roots L ↔ i ∈ C.roots L ∧
      ((1 : DualTorus D) * 1) (Multiplicative.ofAdd (D.datum.coroot i)) = 1
    simp

/-- Stable values on the original roots in the trivial induction. -/
def stable {Place : Type*} (J : Set Place → Node S → ℂ) (W : Set Place) (L : ι) : ℂ :=
  (rootTower σ S).stable (J W) (C.face L).roots

omit [Finite Γ] in
theorem stable_splits [Fintype ι] {Place : Type*} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : LeviSpaces ι V}
    (H : C.Centers G) (P : PlacePartition Place) (J : Set Place → Node S → ℂ)
    (ho : H.rows.Ordinary P J) : SplitsOn P (G.e C.Z) (C.stable J) :=
  H.rows.splitsOn P J ho C.admits_roots (fun _ _ h => C.mono h) (fun _ => rfl)

end RootInduction.Cuts
end Langlands.Endoscopy.Weighted
