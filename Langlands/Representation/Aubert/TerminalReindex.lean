import Langlands.Representation.Aubert.TerminalPresentation

/-! # Reindexing terminal quotients by an order isomorphism -/

noncomputable section
open Finset
universe uI uJ uA uB uX uY uZ

namespace Langlands.Aubert.CutComplex.Diagram

variable {ι : Type uI} {κ : Type uJ} [LinearOrder ι] [LinearOrder κ]
    (A : Diagram.{uI,uA} ι) (B : Diagram.{uJ,uB} κ) (e : ι ≃o κ)

/-- A termwise linear equivalence respecting transitions after an ordered reindexing. -/
structure ReindexComparison where
  equiv : ∀ s, A.Obj s ≃ₗ[ℂ] B.Obj (s.map e.toEquiv.toEmbedding)
  natural : ∀ {s t : Finset ι} (h : s ⊆ t) x,
    B.map (map_subset_map.mpr h) (equiv s x) = equiv t (A.map h x)

namespace ReindexComparison

private theorem sign_map (s : Finset ι) (a : ι) :
    sign (s.map e.toEquiv.toEmbedding) (e a) = sign s a := by
  simp [sign, position, filter_map]

private theorem transport {Z : Type uZ} [AddCommGroup Z] [Module ℂ Z]
    (g : ∀ u, B.Obj u →ₗ[ℂ] Z) {s u v : Finset κ} (h : u = v)
    (hu : s ⊆ u) (hv : s ⊆ v) (z : B.Obj s) (b : κ) :
    sign u b • g u (B.map hu z) = sign v b • g v (B.map hv z) := by
  subst v
  rfl

variable [Fintype ι] [Fintype κ]

private def edges (s : Finset ι) : ↥(univ \ s) ≃ ↥(univ \ s.map e.toEquiv.toEmbedding) :=
  Equiv.ofBijective (fun a => ⟨e a.val, by
    have ha := (mem_sdiff.mp a.property).2
    simpa using ha⟩) <| by
    constructor
    · exact fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
    · rintro ⟨b,hb⟩
      obtain ⟨a,rfl⟩ := e.surjective b
      exact ⟨⟨a, by simpa using hb⟩, rfl⟩

variable {A B e} (E : ReindexComparison A B e)
    {X : Type uX} [AddCommGroup X] [Module ℂ X]
    {Y : Type uY} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type uZ} [AddCommGroup Z] [Module ℂ Z]

theorem outgoing_eq (f : ∀ s, A.Obj s →ₗ[ℂ] Z) (g : ∀ u, B.Obj u →ₗ[ℂ] Z)
    (h : ∀ s x, g _ (E.equiv s x) = f s x) (s : Finset ι) (x : A.Obj s) :
    B.outgoing g _ (E.equiv s x) = A.outgoing f s x := by
  unfold outgoing
  rw [← Equiv.sum_comp (edges e s)]
  apply sum_congr rfl
  intro a _
  change sign (insert (e a.val) _) (e a.val) •
    g _ (B.map (subset_insert (e a.val) _) _) = _
  have he : insert (e a.val) (s.map e.toEquiv.toEmbedding) =
      (insert a.val s).map e.toEquiv.toEmbedding := (map_insert _ _ _).symm
  rw [transport B g he (subset_insert _ _) (map_subset_map.mpr (subset_insert a.val s)),
    E.natural (subset_insert a.val s), h, sign_map]

variable {k : ℕ} (P : A.Presentation k X) (Q : B.Presentation k Y)

private theorem forward : ∃ L : X →ₗ[ℂ] Y, ∀ s x, L (P.gen s x) = Q.gen _ (E.equiv s x) := by
  let f := fun s => (Q.gen _).comp (E.equiv s).toLinearMap
  refine P.exists_desc f ?_ ?_
  · intro s hs
    have h : (s.map e.toEquiv.toEmbedding).card ≠ k := by simpa using hs
    simp [f, Q.gen_zero h]
  · intro s x
    rw [← E.outgoing_eq f Q.gen (fun _ _ => rfl), Q.relation]

private theorem backward : ∃ M : Y →ₗ[ℂ] X, ∀ s x, M (Q.gen _ (E.equiv s x)) = P.gen s x := by
  let g := Equiv.piCongrLeft (fun u => B.Obj u →ₗ[ℂ] X) e.toEquiv.finsetCongr fun s =>
    (P.gen s).comp (E.equiv s).symm.toLinearMap
  have hg (s : Finset ι) (x : A.Obj s) : g _ (E.equiv s x) = P.gen s x := by
    have H : g (s.map e.toEquiv.toEmbedding) = (P.gen s).comp (E.equiv s).symm.toLinearMap :=
      Equiv.piCongrLeft_apply_apply (fun u => B.Obj u →ₗ[ℂ] X) e.toEquiv.finsetCongr
        (fun t => (P.gen t).comp (E.equiv t).symm.toLinearMap) s
    rw [H, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have h0 (u : Finset κ) (hu : u.card ≠ k) : g u = 0 := by
    obtain ⟨s,h⟩ := e.toEquiv.finsetCongr.surjective u
    rw [Equiv.finsetCongr_apply] at h
    subst u
    rw [card_map] at hu
    ext y
    obtain ⟨x,rfl⟩ := (E.equiv s).surjective y
    rw [hg, P.gen_zero hu, LinearMap.zero_apply, LinearMap.zero_apply]
  have hr (u : Finset κ) (y : B.Obj u) : B.outgoing g u y = 0 := by
    obtain ⟨s,h⟩ := e.toEquiv.finsetCongr.surjective u
    rw [Equiv.finsetCongr_apply] at h
    subst u
    obtain ⟨x,rfl⟩ := (E.equiv s).surjective y
    rw [E.outgoing_eq P.gen g hg, P.relation]
  obtain ⟨M,hM⟩ := Q.exists_desc g h0 hr
  exact ⟨M, fun s x => (hM _ _).trans (hg s x)⟩

/-- Reindexing identifies the two terminal quotients in every degree. -/
theorem exists_equiv : ∃ L : X ≃ₗ[ℂ] Y, ∀ s x, L (P.gen s x) = Q.gen _ (E.equiv s x) := by
  obtain ⟨L,hL⟩ := E.forward P Q
  obtain ⟨M,hM⟩ := E.backward P Q
  have hl : M.comp L = LinearMap.id := P.hom_ext fun s x => by
    rw [LinearMap.comp_apply, hL, hM, LinearMap.id_apply]
  have hr : L.comp M = LinearMap.id := by
    apply Q.hom_ext
    intro u y
    obtain ⟨s,h⟩ := e.toEquiv.finsetCongr.surjective u
    rw [Equiv.finsetCongr_apply] at h
    subst u
    obtain ⟨x,rfl⟩ := (E.equiv s).surjective y
    rw [LinearMap.comp_apply, hM, hL, LinearMap.id_apply]
  exact ⟨LinearEquiv.ofLinearMap L M hr hl, hL⟩

end ReindexComparison
end Langlands.Aubert.CutComplex.Diagram
