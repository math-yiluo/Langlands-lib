import Langlands.Ngo.Hitchin.BunDiagonal.BoundedFunctions

/-! # A uniform bound for images of local functions under sections -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Ngo.Hitchin.BunDiagonal

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {Y : Scheme.{u}} (f : Y ⟶ X.left)

abbrev SectionsOver (U : X.left.Opens) := Γ(Y, f ⁻¹ᵁ U)

abbrev locRes {U V : X.left.Opens} (h : V ≤ U) : SectionsOver f U →+* SectionsOver f V :=
  (Y.presheaf.map (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => h hx)).op).hom

lemma locRes_app {U V : X.left.Opens} (h : V ≤ U) (a : Coord X U) :
    locRes f h (f.app U a) = f.app V (restr X h a) := by
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality (homOfLE h).op).symm) a

/-- Pullback by a family of sections followed by a linear functional on parameter functions
has these two properties. -/
structure Projection where
  get : ∀ (U : X.left.Opens), IsAffineOpen U → SectionsOver f U → Coord X U
  scalar : ∀ U hu (a : Coord X U) (b : SectionsOver f U),
    get U hu (f.app U a * b) = a * get U hu b
  natural : ∀ {U V} (hu : IsAffineOpen U) (hv : IsAffineOpen V) (h : V ≤ U) (b : SectionsOver f U),
    get V hv (locRes f h b) = restr X h (get U hu b)

private lemma clear [IsAffineHom f] {U V : X.left.Opens} (hv : IsAffineOpen V)
    (a : Coord X V) (h : X.left.basicOpen a ≤ U) (b : SectionsOver f U) :
    ∃ (n : ℕ) (c : SectionsOver f V), locRes f (X.left.basicOpen_le a) c =
      f.app (X.left.basicOpen a) (restr X (X.left.basicOpen_le a) (a ^ n)) * locRes f h b := by
  let i : X.left.basicOpen a ≤ V := X.left.basicOpen_le a
  let : Algebra (SectionsOver f V) (SectionsOver f (X.left.basicOpen a)) := (locRes f i).toAlgebra
  have : IsLocalization.Away (f.app V a) (SectionsOver f (X.left.basicOpen a)) :=
    (hv.preimage f).isLocalization_of_eq_basicOpen _ (homOfLE (fun _ hx => i hx))
      (f.preimage_basicOpen a)
  obtain ⟨n, c, e⟩ := IsLocalization.Away.surj (f.app V a) (locRes f h b)
  refine ⟨n, c, ?_⟩
  change locRes f h b * locRes f i (f.app V a) ^ n = locRes f i c at e
  rw [← e, mul_comm, locRes_app, map_pow, map_pow]

namespace Charts
variable [SmoothOfRelativeDimension 1 X.hom] [IsAffineHom f] (C : Charts X) (i : C.I)

private lemma pole (b : SectionsOver f (C.U i)) (j : C.I) :
    ∃ d : Coord X (C.U j), d ≠ 0 ∧ ∀ P : Projection f, ∃ y : Coord X (C.U j),
      restr X (inf_le_right (a := C.U i)) y =
        restr X inf_le_right d * restr X inf_le_left (P.get _ (C.affine i) b) := by
  have := reduced X
  have := coord_domain X (C.irred j)
  by_cases hn : (↑(C.U i ⊓ C.U j) : Set X.left).Nonempty
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨a, ha, hx'⟩ := (C.affine j).exists_basicOpen_le (V := C.U i) ⟨x, hx.1⟩ hx.2
    have hne : (↑(X.left.basicOpen a) : Set X.left).Nonempty := ⟨x, hx'⟩
    have anz : a ≠ 0 := by
      rw [Ne, ← basicOpen_eq_bot_iff, ← Opens.not_nonempty_iff_eq_bot, not_not]
      exact hne
    obtain ⟨n, c, hc⟩ := clear f (C.affine j) a ha b
    refine ⟨a ^ n, pow_ne_zero n anz, fun P => ⟨P.get _ (C.affine j) c, ?_⟩⟩
    have hl := le_inf ha (X.left.basicOpen_le a)
    apply restr_injective X hl ((C.irred j).2.open_subset (C.U i ⊓ C.U j).isOpen inf_le_right) hne
    have hv := (C.affine j).basicOpen a
    rw [map_mul, restr_trans, restr_trans, restr_trans,
      ← P.natural (C.affine j) hv, ← P.natural (C.affine i) hv, hc, P.scalar]
  · refine ⟨1, one_ne_zero, fun _ => ⟨0, ?_⟩⟩
    apply TopCat.Presheaf.section_ext X.left.sheaf
    exact fun a ha => (hn ⟨a, ha⟩).elim

lemma uniform_bound [IsProper X.hom] (b : SectionsOver f (C.U i)) :
    ∃ M : Submodule k (Coord X (C.U i)), Module.Finite k M ∧
      ∀ P : Projection f, P.get _ (C.affine i) b ∈ M := by
  choose d hd h using C.pole f i b
  exact ⟨C.bounded i d, C.finite_bounded i d hd, fun P j => h j P⟩

end Charts
end Langlands.Ngo.Hitchin.BunDiagonal
