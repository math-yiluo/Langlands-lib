import Langlands.Ngo.Hitchin.BunDiagonal.CurveCover

/-! # Functions with bounded poles on a finite affine cover -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Ngo.Hitchin.BunDiagonal

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

private lemma compare_extensions [IsReduced X.left] {U V W : X.left.Opens}
    (hv : IsPreirreducible (V : Set X.left))
    (h : (↑(U ⊓ V) : Set X.left).Nonempty) (h' : (↑(V ⊓ W) : Set X.left).Nonempty)
    {x : Coord X U} {y : Coord X V} {z : Coord X W}
    (hy : restr X (inf_le_right (a := U)) y = restr X inf_le_left x)
    (hz : restr X (inf_le_right (a := U)) z = restr X inf_le_left x) :
    restr X (inf_le_left (b := W)) y = restr X inf_le_right z := by
  have hn := inter_nonempty (X := X) hv inf_le_right inf_le_left h h'
  apply restr_injective X inf_le_right (hv.open_subset (V ⊓ W).isOpen inf_le_left) hn
  have e := congrArg (restr X (show (U ⊓ V) ⊓ (V ⊓ W) ≤ U ⊓ V from inf_le_left)) hy
  have e' := congrArg (restr X (show (U ⊓ V) ⊓ (V ⊓ W) ≤ U ⊓ W from
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))) hz
  simp only [restr_trans] at e e' ⊢
  exact e.trans e'.symm

namespace Charts
variable (C : Charts X) (i : C.I)

private lemma extend [IsReduced X.left] (x : Coord X (C.U i))
    (h : ∀ j, (↑(C.U i ⊓ C.U j) : Set X.left).Nonempty →
      ∃ y : Coord X (C.U j), restr X (inf_le_right (a := C.U i)) y = restr X inf_le_left x) :
    ∃ t : Coord X ⊤, restr X le_top t = x := by
  classical
  have ex (j : C.I) : ∃ y : Coord X (C.U j),
      restr X (inf_le_right (a := C.U i)) y = restr X inf_le_left x ∧
      (¬(↑(C.U i ⊓ C.U j) : Set X.left).Nonempty → y = 0) := by
    by_cases hn : (↑(C.U i ⊓ C.U j) : Set X.left).Nonempty
    · obtain ⟨y, hy⟩ := h j hn
      exact ⟨y, hy, fun he => (he hn).elim⟩
    · refine ⟨0, ?_, fun _ => rfl⟩
      apply TopCat.Presheaf.section_ext X.left.sheaf
      exact fun a ha => (hn ⟨a, ha⟩).elim
  choose y hy hy0 using ex
  obtain ⟨t, ht, -⟩ : ∃! t : Γ(X.left, ⊤), ∀ j,
      X.left.presheaf.map (homOfLE le_top).op t = y j :=
    X.left.sheaf.existsUnique_gluing' C.U ⊤ (fun j => homOfLE le_top)
      (fun a _ => Opens.mem_iSup.mpr (C.cover a)) y (by
        intro j l
        by_cases hn : (↑(C.U j ⊓ C.U l) : Set X.left).Nonempty
        · by_cases hj : (↑(C.U i ⊓ C.U j) : Set X.left).Nonempty
          · exact compare_extensions (C.irred j).2 hj hn (hy j) (hy l)
          by_cases hl : (↑(C.U i ⊓ C.U l) : Set X.left).Nonempty
          · have hn' := inter_nonempty (X := X) (C.irred l).2 inf_le_right inf_le_right hl hn
            have hij : (↑(C.U i ⊓ C.U j) : Set X.left).Nonempty :=
              hn'.mono (show (C.U i ⊓ C.U l) ⊓ (C.U j ⊓ C.U l) ≤ C.U i ⊓ C.U j from
                le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
            exact (hj hij).elim
          rw [hy0 j hj, hy0 l hl]
          simp
        · apply TopCat.Presheaf.section_ext X.left.sheaf
          exact fun a ha => (hn ⟨a, ha⟩).elim)
  refine ⟨t, (ht i).trans ?_⟩
  refine restr_injective X (show C.U i ⊓ C.U i ≤ C.U i from inf_le_left)
    (C.irred i).2 (by rw [inf_idem]; exact (C.irred i).1) (hy i)

variable (d : ∀ j, Coord X (C.U j))

/-- Functions that extend to each other chart after multiplication by the indicated function. -/
def bounded : Submodule k (Coord X (C.U i)) where
  carrier := {x | ∀ j, ∃ y : Coord X (C.U j),
    restr X (inf_le_right (a := C.U i)) y =
      restr X inf_le_right (d j) * restr X inf_le_left x}
  zero_mem' j := ⟨0, by simp⟩
  add_mem' hx hz j := by
    obtain ⟨y, hy⟩ := hx j
    obtain ⟨w, hw⟩ := hz j
    exact ⟨y + w, by rw [map_add, hy, hw, map_add, mul_add]⟩
  smul_mem' c _ hx j := by
    obtain ⟨y, hy⟩ := hx j
    exact ⟨c • y, by rw [map_smul, hy, map_smul, mul_smul_comm]⟩

private def numerator (j : C.I) : Coord X (C.U i) →ₗ[k] Coord X (C.U j) :=
  (restr X (inf_le_right (a := C.U i))).toLinearMap.leftInverse.comp
    ((LinearMap.mul k _ (restr X inf_le_right (d j))).comp (restr X inf_le_left).toLinearMap)

private def parts : Coord X (C.U i) →ₗ[k] ∀ j, Coord X (C.U j) ⧸ Ideal.span {d j} :=
  LinearMap.pi fun j => (Ideal.Quotient.mkₐ k (Ideal.span {d j})).toLinearMap.comp
    (C.numerator i d j)

private lemma kernel [IsReduced X.left] (hd : ∀ j, d j ≠ 0) :
    C.bounded i d ⊓ LinearMap.ker (C.parts i d) ≤
      LinearMap.range (restr X (show C.U i ≤ ⊤ from le_top)).toLinearMap := by
  intro x hx
  apply C.extend i x
  intro j hn
  let h : C.U i ⊓ C.U j ≤ C.U j := inf_le_right
  have inj := restr_injective X h (C.irred j).2 hn
  obtain ⟨y, hy⟩ := hx.1 j
  have he : C.numerator i d j x = y := by
    change (restr X h).toLinearMap.leftInverse (restr X h (d j) * restr X inf_le_left x) = _
    rw [← hy]
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj) y
  have hm : Ideal.Quotient.mk (Ideal.span {d j}) (C.numerator i d j x) = 0 :=
    congrFun (LinearMap.mem_ker.mp hx.2) j
  rw [he, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hm
  obtain ⟨z, rfl⟩ := hm
  have := coord_domain X (U := C.U i ⊓ C.U j)
    ⟨hn, (C.irred j).2.open_subset (C.U i ⊓ C.U j).isOpen h⟩
  have hnz : restr X h (d j) ≠ 0 := (map_ne_zero_iff _ inj).mpr (hd j)
  rw [map_mul] at hy
  exact ⟨z, mul_left_cancel₀ hnz hy⟩

lemma finite_bounded [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    (hd : ∀ j, d j ≠ 0) : Module.Finite k (C.bounded i d) := by
  have := reduced X
  have := finite_global X
  have (j : C.I) : Module.Finite k (Coord X (C.U j) ⧸ Ideal.span {d j}) :=
    finite_principal X (C.affine j) (C.irred j) (d j) (hd j)
  rw [Module.Finite.iff_fg]
  apply Submodule.fg_of_fg_map_of_fg_inf_ker (C.parts i d)
  · exact IsNoetherian.noetherian _
  · exact Submodule.FG.of_le (Submodule.fg_range _) (C.kernel i d hd)

end Charts
end Langlands.Ngo.Hitchin.BunDiagonal
