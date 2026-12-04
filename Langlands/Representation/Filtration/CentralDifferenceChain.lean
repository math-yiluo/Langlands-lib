import Langlands.Representation.Filtration.IntertwiningRankFiltrationBound
import Langlands.Representation.Filtration.ObjectDefinitions
import Langlands.Representation.Filtration.HomBounds
import Langlands.Representation.Filtration.CentralEigenspaceSplitting

/-! # Filtrations whose graded pieces are linked by a nilpotent endomorphism

Let `A` be a representation with a finite filtration `0 = F₀ ≤ F₁ ≤ ⋯ ≤ F_m = A` and let `N` be
an endomorphism of `A` with `N(F_{i+1}) ≤ F_i`. If every graded piece is isomorphic to a fixed
representation `σ` whose endomorphisms are scalars, and every induced map
`F_{i+2}/F_{i+1} → F_{i+1}/F_i` is nonzero, then `F_{m-1}` lies in the range of `N`.
Consequently every intertwiner from `A` that kills the range of `N` factors through the top
graded piece `A / F_{m-1}`. -/

open CategoryTheory

namespace Langlands.Filtration.CentralDifferenceChain

universe uK uG uV uW

section Submodules

variable {k : Type uK} [Field k] {X : Type uV} [AddCommGroup X] [Module k X]

/-- If each `F_{i+1}` lies in `F_i + N(F_{i+2})`, then every `F_i` with `i + 1 ≤ m` lies in the
range of `N`. -/
theorem le_range_of_step (F : ℕ → Submodule k X) (N : X →ₗ[k] X) (m : ℕ) (h0 : F 0 = ⊥)
    (hstep : ∀ i, i + 2 ≤ m → F (i + 1) ≤ F i ⊔ (F (i + 2)).map N) :
    ∀ i, i + 1 ≤ m → F i ≤ LinearMap.range N := by
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact bot_le
  | succ i ih =>
    intro hi
    exact (hstep i hi).trans (sup_le (ih (by omega)) (LinearMap.map_le_range))

end Submodules

section Schur

variable {k : Type uK} [Field k] {G : Type uG} [Monoid G]

theorem iso_inv_hom_apply {A S : Rep.{uV} k G} (e : A ≅ S) (x : A) :
    e.inv.hom (e.hom.hom x) = x := by
  have h := congrArg (fun φ : A ⟶ A => φ.hom x) e.hom_inv_id
  simpa only [Rep.hom_comp, Rep.hom_id, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.id_apply] using h

theorem iso_hom_inv_apply {A S : Rep.{uV} k G} (e : A ≅ S) (x : S) :
    e.hom.hom (e.inv.hom x) = x :=
  iso_inv_hom_apply e.symm x

/-- A nonzero intertwiner between two representations isomorphic to a representation whose
endomorphisms are scalars is surjective. -/
theorem surjective_of_ne_zero {A B S : Rep.{uV} k G} (f : A ⟶ B) (eA : A ≅ S) (eB : B ≅ S)
    (hS : ∀ g : S ⟶ S, ∃ c : k, ∀ x, g.hom x = c • x) (hf : ∃ x, f.hom x ≠ 0) :
    Function.Surjective f.hom := by
  obtain ⟨c, hc⟩ := hS (eA.inv ≫ f ≫ eB.hom)
  have hfx : ∀ x, f.hom x = eB.inv.hom (c • eA.hom.hom x) := by
    intro x
    have h := hc (eA.hom.hom x)
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      iso_inv_hom_apply] at h
    rw [← h, iso_inv_hom_apply]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := hf
    apply hx
    rw [hfx, zero_smul, map_zero]
  intro y
  refine ⟨eA.inv.hom (c⁻¹ • eB.hom.hom y), ?_⟩
  rw [hfx, iso_hom_inv_apply, smul_smul, mul_inv_cancel₀ hc0, one_smul, iso_inv_hom_apply]

end Schur

section Filtration

variable {k : Type uK} [Field k] {G : Type uG} [Monoid G] {A : Rep.{uV} k G} {n : ℕ}

/-- One step of the chain argument. If `N` lowers the filtration by one step, the graded
pieces `i` and `i + 1` are isomorphic to a representation `S` whose endomorphisms are scalars,
and `N` does not send `F_{i+2}` into `F_i`, then `F_{i+1} ≤ F_i + N(F_{i+2})`. -/
theorem step_le_sup_map (s : ObjectRepFiltration A n) (N : A ⟶ A)
    (hN : ∀ j : Fin n, ∀ x ∈ (s.subrepresentation j.succ).toSubmodule,
      N.hom x ∈ (s.subrepresentation j.castSucc).toSubmodule)
    {S : Rep.{uV} k G} (hS : ∀ g : S ⟶ S, ∃ c : k, ∀ x, g.hom x = c • x)
    (i : ℕ) (hi : i + 2 ≤ n)
    (e₀ : s.gradedRepresentation ⟨i, by omega⟩ ≅ S)
    (e₁ : s.gradedRepresentation ⟨i + 1, by omega⟩ ≅ S)
    (hne : ∃ x ∈ (s.subrepresentation ⟨i + 2, by omega⟩).toSubmodule,
      N.hom x ∉ (s.subrepresentation ⟨i, by omega⟩).toSubmodule) :
    (s.subrepresentation ⟨i + 1, by omega⟩).toSubmodule ≤
      (s.subrepresentation ⟨i, by omega⟩).toSubmodule ⊔
        (s.subrepresentation ⟨i + 2, by omega⟩).toSubmodule.map N.hom.toLinearMap := by
  set j₀ : Fin n := ⟨i, by omega⟩
  set j₁ : Fin n := ⟨i + 1, by omega⟩
  -- the restriction of `N` from `F_{i+2}` to `F_{i+1}`
  let N' : (s.subrepresentation j₁.succ).toRepresentation.IntertwiningMap
      (s.subrepresentation j₀.succ).toRepresentation :=
    { toLinearMap := (N.hom.toLinearMap.comp
          (s.subrepresentation j₁.succ).toSubmodule.subtype).codRestrict
        (s.subrepresentation j₀.succ).toSubmodule (fun x => hN j₁ x x.2)
      isIntertwining' := by
        intro g
        ext x
        exact Rep.hom_comm_apply N g x }
  -- the inclusion of `F_{i+1}` into `F_{i+2}`
  let ι : (s.subrepresentation j₀.succ).toRepresentation.IntertwiningMap
      (s.subrepresentation j₁.succ).toRepresentation :=
    { toLinearMap := Submodule.inclusion (s.monotone_subrepresentation (Nat.le_succ _))
      isIntertwining' := by
        intro g
        ext x
        rfl }
  have hq : Function.Surjective (s.gradedProjection j₁).hom :=
    s.gradedProjection_surjective j₁
  have hex : ∀ x, (s.gradedProjection j₁).hom x = 0 → ∃ y, ι y = x := by
    intro x hx
    rw [Langlands.CentralEigenspaceSplitting.gradedProjection_eq_zero_iff] at hx
    exact ⟨⟨x, hx⟩, rfl⟩
  have hf : ((s.gradedProjection j₀).hom.comp N').comp ι = 0 := by
    ext y
    change (s.gradedProjection j₀).hom (N' (ι y)) = 0
    rw [Langlands.CentralEigenspaceSplitting.gradedProjection_eq_zero_iff]
    exact hN j₀ y y.2
  obtain ⟨Nbar, hNbar⟩ := exists_comp_eq_of_comp_eq_zero ι (s.gradedProjection j₁).hom hq hex
    ((s.gradedProjection j₀).hom.comp N') hf
  have hNbar_apply : ∀ x, Nbar ((s.gradedProjection j₁).hom x) =
      (s.gradedProjection j₀).hom (N' x) := fun x =>
    congrArg (fun φ => φ x) hNbar
  have hsurj : Function.Surjective (Rep.ofHom Nbar : s.gradedRepresentation j₁ ⟶
      s.gradedRepresentation j₀).hom := by
    apply surjective_of_ne_zero _ e₁ e₀ hS
    obtain ⟨x, hx, hNx⟩ := hne
    refine ⟨(s.gradedProjection j₁).hom ⟨x, hx⟩, ?_⟩
    change Nbar _ ≠ 0
    rw [hNbar_apply, Ne, Langlands.CentralEigenspaceSplitting.gradedProjection_eq_zero_iff]
    exact hNx
  intro y hy
  obtain ⟨w, hw⟩ := hsurj ((s.gradedProjection j₀).hom ⟨y, hy⟩)
  obtain ⟨x, rfl⟩ := hq w
  change Nbar _ = _ at hw
  rw [hNbar_apply, eq_comm, ← sub_eq_zero, ← map_sub, Langlands.CentralEigenspaceSplitting.gradedProjection_eq_zero_iff] at hw
  have hxN : N.hom (x : A) ∈
      (s.subrepresentation ⟨i + 2, by omega⟩).toSubmodule.map N.hom.toLinearMap :=
    ⟨x, x.2, rfl⟩
  have hy' : y = (y - N.hom (x : A)) + N.hom (x : A) := by abel
  rw [hy']
  exact Submodule.add_mem_sup hw hxN

/-- **The chain argument.** If `N` lowers the filtration by one step, all graded pieces are
isomorphic to a representation `S` whose endomorphisms are scalars, and no induced map between
consecutive graded pieces vanishes, then every step below the top lies in the range of `N`. -/
theorem step_le_range (s : ObjectRepFiltration A n) (N : A ⟶ A)
    (hN : ∀ j : Fin n, ∀ x ∈ (s.subrepresentation j.succ).toSubmodule,
      N.hom x ∈ (s.subrepresentation j.castSucc).toSubmodule)
    {S : Rep.{uV} k G} (hS : ∀ g : S ⟶ S, ∃ c : k, ∀ x, g.hom x = c • x)
    (e : ∀ j : Fin n, Nonempty (s.gradedRepresentation j ≅ S))
    (hne : ∀ (i : ℕ) (hi : i + 2 ≤ n), ∃ x ∈ (s.subrepresentation ⟨i + 2, by omega⟩).toSubmodule,
      N.hom x ∉ (s.subrepresentation ⟨i, by omega⟩).toSubmodule) :
    ∀ (i : ℕ) (hi : i + 1 ≤ n),
      (s.subrepresentation ⟨i, by omega⟩).toSubmodule ≤ LinearMap.range N.hom.toLinearMap := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : s.subrepresentation ⟨0, by omega⟩ = ⊥ := s.subrepresentation_zero
    rw [h0]
    exact bot_le
  | succ i ih =>
    intro hi
    obtain ⟨e₀⟩ := e ⟨i, by omega⟩
    obtain ⟨e₁⟩ := e ⟨i + 1, by omega⟩
    exact (step_le_sup_map s N hN hS i hi e₀ e₁ (hne i hi)).trans
      (sup_le (ih (by omega)) LinearMap.map_le_range)

/-- The quotient map from the representation onto its top graded piece. -/
def topProjection (s : ObjectRepFiltration A (n + 1)) :
    A.ρ.IntertwiningMap (s.gradedRepresentation (Fin.last n)).ρ :=
  (s.gradedProjection (Fin.last n)).hom.comp
    { toLinearMap :=
        { toFun := fun x => ⟨x, by
            have h : s.subrepresentation (Fin.last n).succ = ⊤ := s.subrepresentation_last
            rw [h]
            trivial⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      isIntertwining' := fun _ => rfl }

theorem topProjection_surjective (s : ObjectRepFiltration A (n + 1)) :
    Function.Surjective (topProjection s) := by
  intro y
  obtain ⟨x, rfl⟩ := s.gradedProjection_surjective (Fin.last n) y
  exact ⟨x, rfl⟩

theorem topProjection_eq_zero_iff (s : ObjectRepFiltration A (n + 1)) (x : A) :
    topProjection s x = 0 ↔ x ∈ (s.subrepresentation (Fin.last n).castSucc).toSubmodule :=
  Langlands.CentralEigenspaceSplitting.gradedProjection_eq_zero_iff s (Fin.last n) _

/-- If every intertwiner to `π` vanishes on the step below the top, intertwiners to `π`
factor through the top graded piece. -/
theorem rank_intertwiningMap_le_top {W : Type uW} [AddCommGroup W] [Module k W]
    (π : Representation k G W) (s : ObjectRepFiltration A (n + 1))
    (hvan : ∀ f : A.ρ.IntertwiningMap π,
      ∀ x ∈ (s.subrepresentation (Fin.last n).castSucc).toSubmodule, f x = 0) :
    Module.rank k (A.ρ.IntertwiningMap π) ≤
      Module.rank k ((s.gradedRepresentation (Fin.last n)).ρ.IntertwiningMap π) := by
  let ι : (s.subrepresentation (Fin.last n).castSucc).toRepresentation.IntertwiningMap A.ρ :=
    { toLinearMap := (s.subrepresentation (Fin.last n).castSucc).toSubmodule.subtype
      isIntertwining' := fun _ => rfl }
  have hsurj : Function.Surjective (HomSpace.comap π (topProjection s)) := by
    intro f
    obtain ⟨g, hg⟩ := exists_comp_eq_of_comp_eq_zero ι (topProjection s)
      (topProjection_surjective s)
      (fun x hx => ⟨⟨x, (topProjection_eq_zero_iff s x).mp hx⟩, rfl⟩) f
      (by ext y; exact hvan f y y.2)
    exact ⟨g, hg⟩
  exact (LinearMap.rank_le_of_surjective _ hsurj)

/-- **Hom bound from a chain.** Let `N` be an endomorphism killed by every intertwiner to `π`,
lowering the filtration by one step, with all graded pieces isomorphic to `S` whose
endomorphisms are scalars and nonzero induced maps between consecutive pieces. Then the
intertwiners to `π` have rank at most that of the intertwiners from the top graded piece. -/
theorem rank_intertwiningMap_le_of_chain {W : Type uW} [AddCommGroup W] [Module k W]
    (π : Representation k G W) (s : ObjectRepFiltration A (n + 1)) (N : A ⟶ A)
    (hπ : ∀ f : A.ρ.IntertwiningMap π, ∀ x, f (N.hom x) = 0)
    (hN : ∀ j : Fin (n + 1), ∀ x ∈ (s.subrepresentation j.succ).toSubmodule,
      N.hom x ∈ (s.subrepresentation j.castSucc).toSubmodule)
    {S : Rep.{uV} k G} (hS : ∀ g : S ⟶ S, ∃ c : k, ∀ x, g.hom x = c • x)
    (e : ∀ j : Fin (n + 1), Nonempty (s.gradedRepresentation j ≅ S))
    (hne : ∀ (i : ℕ) (hi : i + 2 ≤ n + 1),
      ∃ x ∈ (s.subrepresentation ⟨i + 2, by omega⟩).toSubmodule,
        N.hom x ∉ (s.subrepresentation ⟨i, by omega⟩).toSubmodule) :
    Module.rank k (A.ρ.IntertwiningMap π) ≤
      Module.rank k ((s.gradedRepresentation (Fin.last n)).ρ.IntertwiningMap π) := by
  apply rank_intertwiningMap_le_top π s
  intro f x hx
  have hle := step_le_range s N hN hS e hne n (by omega)
  obtain ⟨y, rfl⟩ := hle hx
  exact hπ f y

end Filtration

end Langlands.Filtration.CentralDifferenceChain
