import Langlands.Representation.Archimedean.HermitianExtremalInvariantsStatement

/-! # The extremal invariants and the opposite nilradical -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Algebra (dualLieRepresentation)
open SpecialLinearWeights (eigen_shift)

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L} (G : HermitianGrading P)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)

private theorem action_commute (X Y : L) (v : V) :
    π X (π Y v) = π ⁅X, Y⁆ v + π Y (π X v) := by
  have h := DFunLike.congr_fun (π.map_lie X Y) v
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at h
  rw [h, sub_add_cancel]

/-- The images of words of length `m` in the negative part, applied to `S`. -/
private def lowerGrade (S : Submodule ℂ V) : ℕ → Submodule ℂ V
  | 0 => S
  | m + 1 => ⨆ X : G.minus, (lowerGrade S m).map (π X)

private theorem lowerGrade_mem_succ {S : Submodule ℂ V} {m : ℕ} (X : G.minus)
    {v : V} (hv : v ∈ lowerGrade G π S m) :
    π X v ∈ lowerGrade G π S (m + 1) :=
  Submodule.mem_iSup_of_mem X ⟨v, hv, rfl⟩

private theorem lowerGrade_k_stable {S : Submodule ℂ V}
    (hS : ∀ X : P.kAlgebra, ∀ v ∈ S, π X v ∈ S) (X : P.kAlgebra) (m : ℕ) :
    lowerGrade G π S m ≤ (lowerGrade G π S m).comap (π X) := by
  induction m with
  | zero => exact hS X
  | succ m ih =>
    change (⨆ Y : G.minus, (lowerGrade G π S m).map (π Y)) ≤
      (lowerGrade G π S (m + 1)).comap (π X)
    refine iSup_le fun Y w hw => ?_
    obtain ⟨v, hv, rfl⟩ := hw
    change π X (π Y v) ∈ lowerGrade G π S (m + 1)
    rw [action_commute]
    exact Submodule.add_mem _ (lowerGrade_mem_succ G π
      ⟨⁅(X : L), (Y : L)⁆, G.lie_mem_minus X.property Y.property⟩ hv)
      (lowerGrade_mem_succ G π Y (ih hv))

private theorem plus_lowerGrade_succ {S : Submodule ℂ V} (hkill : S ≤ G.plusInvariants π)
    (hS : ∀ X : P.kAlgebra, ∀ v ∈ S, π X v ∈ S) (X : G.plus) (m : ℕ) :
    lowerGrade G π S (m + 1) ≤ (lowerGrade G π S m).comap (π X) := by
  induction m with
  | zero =>
    change (⨆ Y : G.minus, S.map (π Y)) ≤ S.comap (π X)
    refine iSup_le fun Y w hw => ?_
    obtain ⟨v, hv, rfl⟩ := hw
    change π X (π Y v) ∈ S
    rw [action_commute, (G.mem_plusInvariants_iff π).mp (hkill hv) X, map_zero, add_zero]
    exact hS ⟨_, G.lie_plus_minus_mem_kAlgebra X.property Y.property⟩ v hv
  | succ m ih =>
    change (⨆ Y : G.minus, (lowerGrade G π S (m + 1)).map (π Y)) ≤
      (lowerGrade G π S (m + 1)).comap (π X)
    refine iSup_le fun Y w hw => ?_
    obtain ⟨v, hv, rfl⟩ := hw
    change π X (π Y v) ∈ lowerGrade G π S (m + 1)
    rw [action_commute]
    exact Submodule.add_mem _
      (lowerGrade_k_stable G π hS
        ⟨_, G.lie_plus_minus_mem_kAlgebra X.property Y.property⟩ (m + 1) hv)
      (lowerGrade_mem_succ G π Y (ih hv))

private theorem iSup_lowerGrade_eq_top (hπ : IsIrreducibleLieRepresentation π)
    {S : Submodule ℂ V} (hS0 : S ≠ ⊥) (hkill : S ≤ G.plusInvariants π)
    (hS : ∀ X : P.kAlgebra, ∀ v ∈ S, π X v ∈ S) :
    (⨆ m : ℕ, lowerGrade G π S m) = ⊤ := by
  let M := ⨆ m : ℕ, lowerGrade G π S m
  have hminus (X : G.minus) : M ≤ M.comap (π X) :=
    iSup_le fun m _ hv => Submodule.mem_iSup_of_mem (m + 1) (lowerGrade_mem_succ G π X hv)
  have hk (X : P.kAlgebra) : M ≤ M.comap (π X) :=
    iSup_le fun m _ hv => Submodule.mem_iSup_of_mem m (lowerGrade_k_stable G π hS X m hv)
  have hplus (X : G.plus) : M ≤ M.comap (π X) := by
    apply iSup_le
    intro m v hv
    change π X v ∈ M
    cases m with
    | zero =>
      rw [(G.mem_plusInvariants_iff π).mp (hkill hv) X]
      exact M.zero_mem
    | succ m =>
      exact Submodule.mem_iSup_of_mem m (plus_lowerGrade_succ G π hkill hS X m hv)
  have hstable (X : L) (v : V) (hv : v ∈ M) : π X v ∈ M := by
    have hX : X = G.projMinus X + G.projZero X + G.projPlus X := by
      rw [G.projMinus_apply, G.projZero_apply, G.projPlus_apply]
      module
    rw [hX, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    exact M.add_mem (M.add_mem (hminus ⟨_, G.projMinus_mem_minus X⟩ hv)
      (hk ⟨_, G.projZero_mem_kAlgebra X⟩ hv)) (hplus ⟨_, G.projPlus_mem_plus X⟩ hv)
  apply (hπ.2 M hstable).resolve_left
  intro hbot
  exact hS0 (le_bot_iff.mp (hbot ▸ le_iSup_of_le 0 (le_refl S) : S ≤ ⊥))

private theorem lowerGrade_eigenspace {lam : ℂ} {S : Submodule ℂ V}
    (hS : S ≤ (π G.element).eigenspace lam) (m : ℕ) :
    lowerGrade G π S m ≤ (π G.element).eigenspace (lam - (m : ℂ)) := by
  induction m with
  | zero => simpa only [lowerGrade, Nat.cast_zero, sub_zero] using hS
  | succ m ih =>
    change (⨆ X : G.minus, (lowerGrade G π S m).map (π X)) ≤ _
    refine iSup_le fun X w hw => ?_
    obtain ⟨v, hv, rfl⟩ := hw
    have h : π G.element * π X - π X * π G.element = (-1 : ℂ) • π X := by
      rw [← Ring.lie_def, ← π.map_lie, G.mem_minus_iff.mp X.property, map_neg, neg_one_smul]
    have hshift := eigen_shift h (Module.End.mem_eigenspace_iff.mp (ih hv))
    apply Module.End.mem_eigenspace_iff.mpr
    rw [Nat.cast_succ, sub_add_eq_sub_sub, sub_eq_add_neg]
    exact hshift

private theorem lowerGrade_succ_le_minusImages (S : Submodule ℂ V) (m : ℕ) :
    lowerGrade G π S (m + 1) ≤ G.minusImages π :=
  iSup_le fun X w hw => by
    obtain ⟨v, _, rfl⟩ := hw
    exact Submodule.mem_iSup_of_mem X ⟨v, rfl⟩

private theorem sup_minusImages_eq_top (hπ : IsIrreducibleLieRepresentation π)
    {S : Submodule ℂ V} (hS0 : S ≠ ⊥) (hkill : S ≤ G.plusInvariants π)
    (hS : ∀ X : P.kAlgebra, ∀ v ∈ S, π X v ∈ S) :
    S ⊔ G.minusImages π = ⊤ := by
  have hle : (⨆ m : ℕ, lowerGrade G π S m) ≤ S ⊔ G.minusImages π := by
    apply iSup_le
    intro m
    cases m with
    | zero => exact le_sup_left
    | succ m => exact (lowerGrade_succ_le_minusImages G π S m).trans le_sup_right
  exact top_unique ((iSup_lowerGrade_eq_top G π hπ hS0 hkill hS) ▸ hle)

private theorem minusImages_k_stable (X : P.kAlgebra) :
    G.minusImages π ≤ (G.minusImages π).comap (π X) := by
  refine iSup_le fun Y w hw => ?_
  obtain ⟨v, rfl⟩ := hw
  change π X (π Y v) ∈ G.minusImages π
  rw [action_commute]
  exact Submodule.add_mem _
    (Submodule.mem_iSup_of_mem ⟨_, G.lie_mem_minus X.property Y.property⟩ ⟨v, rfl⟩)
    (Submodule.mem_iSup_of_mem Y ⟨π X v, rfl⟩)

private theorem top_eigenspace_properties [FiniteDimensional ℂ V] [Nontrivial V] :
    ∃ (lam : ℂ), (π G.element).eigenspace lam ≠ ⊥ ∧
      (π G.element).eigenspace lam ≤ G.plusInvariants π ∧
      ∀ (X : P.kAlgebra), ∀ v ∈ (π G.element).eigenspace lam,
        π X v ∈ (π G.element).eigenspace lam := by
  let H := π G.element
  obtain ⟨lam, hlam, hmax⟩ := Set.exists_max_image {z : ℂ | H.HasEigenvalue z} Complex.re
    H.finite_hasEigenvalue (Module.End.exists_eigenvalue H)
  refine ⟨lam, Module.End.hasEigenvalue_iff.mp hlam, ?_, ?_⟩
  · intro v hv
    rw [G.mem_plusInvariants_iff]
    intro X
    have hbracket : H * π X - π X * H = (1 : ℂ) • π X := by
      change π G.element * π X - π X * π G.element = _
      rw [← Ring.lie_def, ← π.map_lie, G.mem_plus_iff.mp X.property, one_smul]
    have hshift := eigen_shift hbracket (Module.End.mem_eigenspace_iff.mp hv)
    by_contra hn
    have he := Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hshift, hn⟩)
    have hb := hmax _ he
    rw [Complex.add_re, Complex.one_re] at hb
    linarith
  · intro X v hv
    have hbracket : H * π X - π X * H = (0 : ℂ) • π X := by
      change π G.element * π X - π X * π G.element = _
      rw [← Ring.lie_def, ← π.map_lie, (G.mem_kAlgebra_iff X).mp X.property, map_zero, zero_smul]
    exact Module.End.mem_eigenspace_iff.mpr (by
      simpa only [add_zero] using eigen_shift hbracket (Module.End.mem_eigenspace_iff.mp hv))

private theorem isCompl_plusInvariants_minusImages [FiniteDimensional ℂ V]
    (hπ : IsIrreducibleLieRepresentation π) :
    IsCompl (G.plusInvariants π) (G.minusImages π) := by
  let : Nontrivial V := hπ.1
  obtain ⟨lam, hS0, hkill, hS⟩ := top_eigenspace_properties G π
  let H := π G.element
  let S := H.eigenspace lam
  let A := G.plusInvariants π
  let B := G.minusImages π
  let B' := ⨆ m : ℕ, lowerGrade G π S (m + 1)
  have hgen : (⨆ m : ℕ, lowerGrade G π S m) = ⊤ := iSup_lowerGrade_eq_top G π hπ hS0 hkill hS
  have hBB' : B ≤ B' := by
    refine iSup_le fun X w hw => ?_
    obtain ⟨v, rfl⟩ := hw
    have hmove : (⨆ m : ℕ, lowerGrade G π S m) ≤ B'.comap (π X) :=
      iSup_le fun m _ hv => Submodule.mem_iSup_of_mem m (lowerGrade_mem_succ G π X hv)
    rw [hgen] at hmove
    exact hmove Submodule.mem_top
  have hB' : B' ≤ ⨆ z ∈ {z : ℂ | z.re < lam.re}, H.eigenspace z := by
    refine iSup_le fun m _ hv => ?_
    have hz : (lam - ((m + 1 : ℕ) : ℂ)).re < lam.re := by
      rw [Complex.sub_re, Complex.natCast_re]
      exact sub_lt_self _ (by positivity)
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hz
      (lowerGrade_eigenspace G π (le_refl S) (m + 1) hv))
  have hSB : Disjoint S B :=
    ((Module.End.eigenspaces_iSupIndep H).disjoint_biSup
      (y := {z : ℂ | z.re < lam.re}) (x := lam) (by simp)).mono_right (hBB'.trans hB')
  have hBtop : B ≠ ⊤ := by
    intro htop
    exact hS0 (by simpa only [htop, disjoint_top] using hSB)
  have hAB : Disjoint A B := by
    rw [disjoint_iff]
    by_contra hne
    have htop : (⨆ m : ℕ, lowerGrade G π (A ⊓ B) m) = ⊤ :=
      iSup_lowerGrade_eq_top G π hπ hne inf_le_left fun X v hv =>
        ⟨G.plusInvariants_stable π X hv.1, minusImages_k_stable G π X hv.2⟩
    have hle : (⨆ m : ℕ, lowerGrade G π (A ⊓ B) m) ≤ B := by
      apply iSup_le
      intro m
      cases m with
      | zero => exact inf_le_right
      | succ m => exact lowerGrade_succ_le_minusImages G π (A ⊓ B) m
    exact hBtop (top_unique (htop ▸ hle))
  refine ⟨hAB, ?_⟩
  exact codisjoint_iff.mpr (sup_minusImages_eq_top G π hπ
    (fun h => hS0 (le_bot_iff.mp (h ▸ hkill))) le_rfl
    (fun X _ hv => G.plusInvariants_stable π X hv))

private theorem isIrreducible_plusInvariants [FiniteDimensional ℂ V]
    (hπ : IsIrreducibleLieRepresentation π)
    (hcomp : IsCompl (G.plusInvariants π) (G.minusImages π)) :
    IsIrreducibleLieRepresentation (G.plusInvariantLie π) := by
  let : Nontrivial V := hπ.1
  obtain ⟨_, hE0, hkill, _⟩ := top_eigenspace_properties G π
  let A := G.plusInvariants π
  let B := G.minusImages π
  have hA0 : A ≠ ⊥ := fun h => hE0 (le_bot_iff.mp (h ▸ hkill))
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hA0, fun W hW => ?_⟩
  by_cases hW0 : W = ⊥
  · exact Or.inl hW0
  right
  let S := W.map A.subtype
  have hS0 : S ≠ ⊥ := by
    intro hbot
    apply hW0
    refine (Submodule.eq_bot_iff W).mpr fun a ha => Subtype.ext ?_
    have haV : (a : V) ∈ (⊥ : Submodule ℂ V) :=
      hbot ▸ (show (a : V) ∈ S from ⟨a, ha, rfl⟩)
    simpa using haV
  have hSA : S ≤ A := by
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  have hstable (X : P.kAlgebra) : ∀ v ∈ S, π X v ∈ S := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨G.plusInvariantLie π X a, hW X a ha, rfl⟩
  have htop : S ⊔ B = ⊤ := sup_minusImages_eq_top G π hπ hS0 hSA hstable
  apply top_unique
  intro a _
  obtain ⟨s, hs, b, hb, hsb⟩ := Submodule.mem_sup.mp
    (htop ▸ (Submodule.mem_top : (a : V) ∈ (⊤ : Submodule ℂ V)))
  have hbA : b ∈ A := by
    rw [show b = (a : V) - s from eq_sub_of_add_eq' hsb]
    exact A.sub_mem a.property (hSA hs)
  have hb0 := Submodule.disjoint_def.mp hcomp.disjoint b hbA hb
  rw [hb0, add_zero] at hsb
  obtain ⟨a', ha', hae⟩ := hsb ▸ hs
  exact (Subtype.ext hae : a' = a) ▸ ha'

private theorem dual_minusInvariants_equiv
    (hcomp : IsCompl (G.plusInvariants π) (G.minusImages π)) :
    ∃ e : G.minusInvariants (dualLieRepresentation π) ≃ₗ[ℂ]
        Module.Dual ℂ (G.plusInvariants π),
      ∀ f v, e f v = f.val v.val := by
  let A := G.plusInvariants π
  let B := G.minusImages π
  let N := G.minusInvariants (dualLieRepresentation π)
  let restrict : N →ₗ[ℂ] Module.Dual ℂ A := A.subtype.dualMap.comp N.subtype
  have hvanish (f : N) : B ≤ LinearMap.ker f.val := by
    refine iSup_le fun X w hw => ?_
    obtain ⟨v, rfl⟩ := hw
    have hX := (G.mem_minusInvariants_iff (dualLieRepresentation π)).mp f.property X
    have hv := LinearMap.congr_fun hX v
    rw [Langlands.Algebra.dualLieRepresentation_apply, LinearMap.zero_apply] at hv
    exact LinearMap.mem_ker.mpr (neg_eq_zero.mp hv)
  have hinj : Function.Injective restrict := by
    intro f g hfg
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
      (hcomp.sup_eq_top ▸ (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V)))
    have he := LinearMap.congr_fun hfg ⟨a, ha⟩
    change f.val a = g.val a at he
    rw [map_add, map_add, he, LinearMap.mem_ker.mp (hvanish f hb),
      LinearMap.mem_ker.mp (hvanish g hb)]
  have hsurj : Function.Surjective restrict := by
    intro f
    let e := A.prodEquivOfIsCompl B hcomp
    let proj : V →ₗ[ℂ] A := (LinearMap.fst ℂ A B).comp e.symm.toLinearMap
    let F : Module.Dual ℂ V := f.comp proj
    have hF : F ∈ N := by
      apply (G.mem_minusInvariants_iff (dualLieRepresentation π)).mpr
      intro X
      apply LinearMap.ext
      intro v
      have hb : π X v ∈ B := Submodule.mem_iSup_of_mem X ⟨v, rfl⟩
      rw [Langlands.Algebra.dualLieRepresentation_apply, LinearMap.zero_apply]
      change -f ((e.symm (π X v)).1) = 0
      rw [show e.symm (π X v) = (0, (⟨π X v, hb⟩ : B)) from
        Submodule.prodEquivOfIsCompl_symm_apply_right A B hcomp ⟨π X v, hb⟩]
      simp
    refine ⟨⟨F, hF⟩, LinearMap.ext ?_⟩
    intro a
    change f ((e.symm (a : V)).1) = f a
    rw [show e.symm (a : V) = (a, 0) from
      Submodule.prodEquivOfIsCompl_symm_apply_left A B hcomp a]
  exact ⟨LinearEquiv.ofBijective restrict ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

theorem hermitianExtremalInvariantsStatement : HermitianExtremalInvariantsStatement := by
  intro K _ L _ _ P G V _ _ _ π hπ
  have hcomp := isCompl_plusInvariants_minusImages G π hπ
  exact ⟨hcomp, isIrreducible_plusInvariants G π hπ hcomp, dual_minusInvariants_equiv G π hcomp⟩

end Langlands.Archimedean
