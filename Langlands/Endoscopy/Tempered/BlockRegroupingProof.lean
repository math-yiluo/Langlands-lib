import Langlands.Endoscopy.Tempered.BlockRegroupingStatement
import Langlands.Endoscopy.Tempered.SignedCyclesProof
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonReflectedHaar
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Signed cycles of groups of varying widths -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory

universe i g a

namespace BlockRegrouping

variable {I : Type i} {H : ℕ → Type g}

private def taggedFlip (θ : ∀ r, H r → H r) (p : Σ r, H r) : Σ r, H r :=
  ⟨p.1, θ p.1 p.2⟩

private theorem tagged_involutive (θ : ∀ r, H r → H r) (hθ : ∀ r, Function.Involutive (θ r)) :
    Function.Involutive (taggedFlip θ) := by
  rintro ⟨r, x⟩
  simp only [taggedFlip, hθ r x]

private theorem tagged_cast (θ : ∀ r, H r → H r) {r s : ℕ} (h : r = s) (e : ZMod 2) (x : H r) :
    (⟨s, flipBy (θ s) e (cast (congrArg H h) x)⟩ : Σ r, H r) =
      flipBy (taggedFlip θ) e ⟨r, x⟩ := by
  subst s
  unfold flipBy
  split <;> rfl

private def tag (d : I → ℕ) (x : ∀ k, H (d k)) (k : I) : Σ r, H r := ⟨d k, x k⟩

private theorem tag_semiconj (d : I → ℕ) (σ : Equiv.Perm I) (size : ∀ k, d (σ k) = d k)
    (ε : I → ZMod 2) (θ : ∀ r, H r → H r) :
    Function.Semiconj (tag d) (permuteBlocks d σ size ε θ) (signedAction (taggedFlip θ) σ ε) := by
  intro x
  funext k
  exact tagged_cast θ (size k) (ε k) (x (σ k))

private theorem tag_injective (d : I → ℕ) : Function.Injective (tag (H := H) d) := by
  intro x y h
  funext k
  exact eq_of_heq (Sigma.mk.inj (congrFun h k)).2

/-- Currying a finite product over a dependent sum gives the iterated product. -/
private theorem measurePreserving_curry {J : Type*} [Fintype J] {K : J → Type*}
    [∀ j, Fintype (K j)] {X : J → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun j (_ : K j) => X j))
      (Measure.pi fun p : Σ j, K j => μ p.1)
      (Measure.pi fun j => Measure.pi fun _ : K j => μ j) := by
  let e := MeasurableEquiv.piCurry (fun j (_ : K j) => X j)
  refine ⟨e.measurable, e.map_apply_eq_iff_map_symm_apply_eq.mpr (Measure.pi_eq ?_)⟩
  intro s _
  have pre : e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun j => Set.univ.pi (fun k : K j => s ⟨j, k⟩)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h j k => h ⟨j, k⟩, fun h p => h p.1 p.2⟩
  rw [MeasurableEquiv.map_apply, pre, Measure.pi_pi, Fintype.prod_sigma]
  simp only [Measure.pi_pi]

variable [∀ r, Group (H r)] [∀ r, TopologicalSpace (H r)]

/-- Transport along an equality of widths followed by the indicated flip. -/
private def coordinate (θ : ∀ r, H r ≃ₜ* H r) {r s : ℕ} (h : r = s) (e : ZMod 2) :
    H r ≃ₜ* H s := by
  subst s
  exact if e = 0 then ContinuousMulEquiv.refl _ else θ r

private theorem coordinate_apply (θ : ∀ r, H r ≃ₜ* H r) {r s : ℕ} (h : r = s)
    (e : ZMod 2) (x : H r) :
    coordinate θ h e x = flipBy (θ s) e (cast (congrArg H h) x) := by
  subst s
  by_cases he : e = 0 <;> simp [coordinate, flipBy, he]

variable {d : I → ℕ} {C : CycleCoordinates I} {n : Fin C.n → ℕ}

/-- Read the blocks in cycle order, change each coordinate, and group by cycle. -/
private def chart (hd : ∀ j k, d (C.pos ⟨j, k⟩) = n j) (θ : ∀ r, H r ≃ₜ* H r) :
    (∀ i, H (d i)) ≃ₜ* (∀ j, Fin (C.m j + 1) → H (n j)) := by
  let reindex := (Homeomorph.piCongrLeft (Y := fun i => H (d i)) C.pos).symm
  let change := Homeomorph.piCongrRight (fun p : Σ j, Fin (C.m j + 1) =>
    (coordinate θ (hd p.1 p.2) (C.change p.1 p.2)).toHomeomorph)
  let curry : (∀ p : Σ j, Fin (C.m j + 1), H (n p.1)) ≃ₜ (∀ j, Fin (C.m j + 1) → H (n j)) :=
    { toEquiv := Equiv.piCurry (fun j (_ : Fin (C.m j + 1)) => H (n j))
      continuous_toFun := continuous_pi fun j => continuous_pi fun k =>
        continuous_apply (A := fun p : Σ j, Fin (C.m j + 1) => H (n p.1)) ⟨j, k⟩
      continuous_invFun := continuous_pi fun p =>
        (continuous_apply (A := fun _ : Fin (C.m p.1 + 1) => H (n p.1)) p.2).comp
          (continuous_apply (A := fun j => Fin (C.m j + 1) → H (n j)) p.1) }
  refine { (reindex.trans change).trans curry with map_mul' := ?_ }
  intro x y
  funext j k
  exact map_mul (coordinate θ (hd j k) (C.change j k)) (x (C.pos ⟨j, k⟩)) (y (C.pos ⟨j, k⟩))

private theorem chart_apply (hd : ∀ j k, d (C.pos ⟨j, k⟩) = n j) (θ : ∀ r, H r ≃ₜ* H r)
    (x : ∀ i, H (d i)) (j : Fin C.n) (k : Fin (C.m j + 1)) :
    chart hd θ x j k = coordinate θ (hd j k) (C.change j k) (x (C.pos ⟨j, k⟩)) := rfl

section Haar

variable [∀ r, IsTopologicalGroup (H r)] [∀ r, T2Space (H r)]
  [∀ r, LocallyCompactSpace (H r)] [∀ r, SecondCountableTopology (H r)]
  [∀ r, MeasurableSpace (H r)] [∀ r, BorelSpace (H r)]

private theorem measurePreserving_coordinate (θ : ∀ r, H r ≃ₜ* H r)
    (hθ : ∀ r, Function.Involutive (θ r)) (μ : ∀ r, Measure (H r)) [∀ r, (μ r).IsHaarMeasure]
    {r s : ℕ} (h : r = s) (e : ZMod 2) :
    MeasurePreserving (coordinate θ h e) (μ r) (μ s) := by
  subst s
  by_cases he : e = 0
  · simp only [coordinate, ite_eq_left he]
    exact MeasurePreserving.id (μ r)
  · simp only [coordinate, ite_eq_right he]
    exact RankinSelberg.measurePreserving_involutive_automorphism (θ r) (hθ r) (μ r)

private theorem measurePreserving_chart [Fintype I] (hd : ∀ j k, d (C.pos ⟨j, k⟩) = n j)
    (θ : ∀ r, H r ≃ₜ* H r) (hθ : ∀ r, Function.Involutive (θ r))
    (μ : ∀ r, Measure (H r)) [∀ r, (μ r).IsHaarMeasure] :
    MeasurePreserving (chart hd θ) (Measure.pi fun i => μ (d i))
      (Measure.pi fun j => Measure.pi fun _ : Fin (C.m j + 1) => μ (n j)) := by
  have h₁ := (measurePreserving_piCongrLeft (fun i => μ (d i)) C.pos).symm
  have h₂ := measurePreserving_pi (fun p : Σ j, Fin (C.m j + 1) => μ (d (C.pos p)))
    (fun p => μ (n p.1)) (f := fun p => ⇑(coordinate θ (hd p.1 p.2) (C.change p.1 p.2)))
    (fun p => measurePreserving_coordinate θ hθ μ (hd p.1 p.2) (C.change p.1 p.2))
  have h₃ := measurePreserving_curry (K := fun j => Fin (C.m j + 1)) (fun j => μ (n j))
  exact h₃.comp (h₂.comp h₁)

end Haar

section Character

variable (θ : ∀ r, H r ≃ₜ* H r) (N : ∀ r, Subgroup (H r)) (χ : ∀ r, N r →* ℂˣ)

/-- A changed coordinate in the subgroup comes from an entry of the original
subgroup with exactly the same character value. -/
private theorem coordinate_character (hχ : ∀ r, PreservesCharacter (θ r).toMonoidHom (N r) (χ r))
    {r s : ℕ} (h : r = s) (e : ZMod 2) (x : H r) (y : N s) (hy : coordinate θ h e x = y) :
    x ∈ N r ∧ ∀ hx : x ∈ N r, χ r ⟨x, hx⟩ = χ s y := by
  subst s
  rcases y with ⟨y, hy'⟩
  change coordinate θ _ e x = y at hy
  subst y
  by_cases he : e = 0
  · simp only [coordinate, ite_eq_left he, ContinuousMulEquiv.refl_apply] at hy' ⊢
    exact ⟨hy', fun _ => trivial⟩
  · simp only [coordinate, ite_eq_right he] at hy' ⊢
    refine ⟨?_, fun hx => ((hχ r).2 ⟨x, hx⟩ hy').symm⟩
    rw [← (hχ r).1]
    exact hy'

private theorem exists_axis [Fintype I] (hd : ∀ j k, d (C.pos ⟨j, k⟩) = n j)
    (hχ : ∀ r, PreservesCharacter (θ r).toMonoidHom (N r) (χ r)) (j : Fin C.n) :
    ∃ axis : cycleSubgroup (N (n j)) (C.m j) →* (∀ i, ↥(N (d i))),
      ∀ u, chart hd θ (fun i => (axis u i).val) = Pi.mulSingle j u.val ∧
        ∏ i, χ (d i) (axis u i) = cycleCharacter (N (n j)) (C.m j) (χ (n j)) u := by
  -- First pull the axis back in the ambient groups.
  let embed := (chart hd θ).symm.toMonoidHom.comp
    ((MonoidHom.mulSingle (fun l => Fin (C.m l + 1) → H (n l)) j).comp
      (cycleSubgroup (N (n j)) (C.m j)).subtype)
  have hEmbed (u) : chart hd θ (embed u) = Pi.mulSingle j u.val :=
    (chart hd θ).apply_symm_apply _
  -- The same axis in the product of subgroups, before pulling back.
  let entry (u : cycleSubgroup (N (n j)) (C.m j)) : ∀ l, Fin (C.m l + 1) → N (n l) :=
    Pi.mulSingle j (fun k => cycleSubgroupEval (N (n j)) (C.m j) k u)
  have hEntry (u) (l : Fin C.n) (k : Fin (C.m l + 1)) :
      coordinate θ (hd l k) (C.change l k) (embed u (C.pos ⟨l, k⟩)) = (entry u l k).val := by
    rw [← chart_apply hd, hEmbed]
    by_cases hl : l = j
    · subst l
      simp only [entry, Pi.mulSingle_eq_same]
      rfl
    · simp only [entry, Pi.mulSingle_eq_of_ne hl]
      rfl
  have hCoord (u) (l : Fin C.n) (k : Fin (C.m l + 1)) :=
    coordinate_character θ N χ hχ (hd l k) (C.change l k) _ _ (hEntry u l k)
  have hMem (u) (i : I) : embed u i ∈ N (d i) := by
    obtain ⟨⟨l, k⟩, rfl⟩ := C.pos.surjective i
    exact (hCoord u l k).1
  let axis : cycleSubgroup (N (n j)) (C.m j) →* (∀ i, ↥(N (d i))) :=
    { toFun := fun u i => ⟨embed u i, hMem u i⟩
      map_one' := funext fun i => Subtype.ext (congrFun (map_one embed) i)
      map_mul' := fun u v => funext fun i => Subtype.ext (congrFun (map_mul embed u v) i) }
  refine ⟨axis, fun u => ⟨hEmbed u, ?_⟩⟩
  calc
    ∏ i, χ (d i) (axis u i) = ∏ l, ∏ k, χ (n l) (entry u l k) := by
      rw [← C.pos.prod_comp (fun i => χ (d i) (axis u i)), Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun l _ => Finset.prod_congr rfl fun k _ =>
        (hCoord u l k).2 _
    _ = ∏ k, χ (n j) (entry u j k) := by
      apply Fintype.prod_eq_single j
      intro l hl
      simp [entry, Pi.mulSingle_eq_of_ne hl]
    _ = cycleCharacter (N (n j)) (C.m j) (χ (n j)) u := by
      simp only [entry, Pi.mulSingle_eq_same, cycleCharacter, MonoidHom.finsetProd_apply,
        MonoidHom.comp_apply]

end Character

private theorem tagged_read (hd : ∀ j k, d (C.pos ⟨j, k⟩) = n j) (θ : ∀ r, H r ≃ₜ* H r)
    (x : ∀ i, H (d i)) (j : Fin C.n) (k : Fin (C.m j + 1)) :
    (⟨n j, chart hd θ x j k⟩ : Σ r, H r) =
      C.read (taggedFlip (fun r => θ r)) (tag d x) j k := by
  rw [chart_apply, coordinate_apply]
  exact tagged_cast (fun r => θ r) (hd j k) (C.change j k) (x (C.pos ⟨j, k⟩))

end BlockRegrouping

open BlockRegrouping

/-- A single choice of signed cycles regroups all block families, preserving the
product Haar measures and transporting each subgroup character along its axis. -/
theorem blockRegrouping : BlockRegroupingStatement.{i, g, a} := by
  intro I _ d σ size ε
  obtain ⟨C, l, hl, hsign, hrot, hparity, hact, hlabels⟩ := signedCycles.{i, g, a} σ ε
  let n (j : Fin C.n) := d (C.pos ⟨j,0⟩)
  -- Widths are fixed labels with the identity involution.
  let b : I → ULift.{a} ℕ := fun i => ⟨d i⟩
  have hfixed : signedAction id σ ε b = b := by
    funext i
    simp [signedAction, flipBy, b, size i]
  have hd (j) (k) : d (C.pos ⟨j, k⟩) = n j := by
    have h := (hlabels id (fun _ => rfl) b hfixed j).1 k
    simpa [CycleCoordinates.read, flipBy, b, n] using congrArg ULift.down h
  refine ⟨C, n, hd, l, hl, hsign, hrot, hparity (fun i => (d i : ZMod 2))
    (fun i => by rw [size i]), hlabels, ?_⟩
  intro H _ _ _ _ _ _ _ _ θ hθ T
  let f : ∀ r, H r → H r := fun r => θ r
  have semi : Function.Semiconj (tag d) T (signedAction (taggedFlip f) σ ε) :=
    tag_semiconj d σ size ε f
  have action (x : ∀ i, H (d i)) := hact (taggedFlip f) (tagged_involutive f hθ) (tag d x)
  refine ⟨fun x => tag_injective d ((semi.iterate_right l x).trans (action x).1),
    chart hd θ, ?_, ?_, fun μ _ => (measurePreserving_chart hd θ hθ μ).map_eq,
    fun N χ hχ => exists_axis θ N χ hd hχ⟩
  · intro x j k
    rw [chart_apply, coordinate_apply]
  · intro x j k
    have inj : Function.Injective (Sigma.mk (β := H) (n j)) :=
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    apply inj
    rw [tagged_read, semi x, (action x).2.2 j k]
    split
    · rw [← tagged_read hd θ]
      exact (tagged_cast f rfl (C.sign j) (chart hd θ x j 0)).symm
    · exact (tagged_read hd θ x j _).symm

end Langlands.Endoscopy.Tempered
