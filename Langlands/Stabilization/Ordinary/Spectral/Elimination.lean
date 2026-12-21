import Langlands.Stabilization.Ordinary.UnstableProducts

/-! # Removing local restrictions from a product identity -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Spectral

open Function TestRestrictions

section Local

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Inside `J`, the tests already in `K` and the parabolic component spaces
contained in `J` span `J`. -/
def ComponentCover (K J : Submodule ℂ E) (par : Set (Submodule ℂ E)) : Prop :=
  J ≤ J ⊓ K ⊔ ⨆ A ∈ par, ⨆ (_ : A ≤ J), A

/-- A finite decomposition respecting `J` suffices if each contributing component
is either already covered by `K` inside `J`, or parabolic and contained in `J`. -/
theorem ComponentCover.of_decomposition {K J : Submodule ℂ E} {par : Set (Submodule ℂ E)}
    {ι : Type*} (A : ι → Submodule ℂ E)
    (hsplit : ∀ x ∈ J, ∃ (s : Finset ι) (g : ι → E), (∑ i ∈ s, g i) = x ∧
      ∀ i ∈ s, g i ∈ A i ⊓ J)
    (hcomponent : ∀ i, A i ⊓ J ≤ K ∨ (A i ∈ par ∧ A i ≤ J)) :
    ComponentCover K J par := by
  intro x hx
  obtain ⟨s, g, rfl, hg⟩ := hsplit x hx
  apply Submodule.sum_mem
  intro i hi
  rcases hcomponent i with h | ⟨hpar, hJ⟩
  · exact Submodule.mem_sup_left ⟨(hg i hi).2, h (hg i hi)⟩
  · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (A i)
      (Submodule.mem_iSup_of_mem hpar (Submodule.mem_iSup_of_mem hJ (hg i hi).1)))

/-- If one can remove the stronger restriction on each parabolic component, one
can remove the weaker restriction throughout a covered space. -/
theorem ComponentCover.remove {K J D L : Submodule ℂ E} {par : Set (Submodule ℂ E)}
    (h : ComponentCover K J par) (hDK : D ≤ K) (h0 : J ⊓ K ≤ L)
    (hstep : ∀ A ∈ par, A ⊓ D ≤ L → A ≤ L) : J ≤ L := by
  refine le_trans h (sup_le h0 (iSup_le fun A => iSup_le fun hA => iSup_le fun hJ => ?_))
  exact hstep A hA ((inf_le_inf hJ hDK).trans h0)

end Local

variable {V : Type*} [DecidableEq V] {H : V → Type*} [∀ v, AddCommGroup (H v)]
  [∀ v, Module ℂ (H v)] {T : Type*} [AddCommGroup T] [Module ℂ T]
  {p : MultilinearMap ℂ H T} {W : Submodule ℂ T}
  {C K D : ∀ v, Submodule ℂ (H v)} {par : ∀ v, Set (Submodule ℂ (H v))}

/-- The implication in Lemma 5.1 at one place, for fixed factors away from it.
`W` is the subspace on which the desired identity holds. -/
def RemoveAt (p : MultilinearMap ℂ H T) (W : Submodule ℂ T) (v : V)
    (D : Submodule ℂ (H v)) (par : Set (Submodule ℂ (H v))) : Prop :=
  ∀ (f : ∀ w, H w) A, A ∈ par → A ⊓ D ≤ W.comap (p.toLinearMap f v) →
    A ≤ W.comap (p.toLinearMap f v)

/-- At an auxiliary place `v`, first impose superscript `00` and then evaluate
the unrestricted identity on the unit `u` of the unramified Hecke algebra. -/
theorem at_auxiliary {U : Submodule ℂ T} {S F : Set V} {v : V} (hv : v ∈ F)
    (hDK : D v ≤ K v) (hstep : RemoveAt p W v (D v) (par v))
    (hres : globalDoubleZero p (twoPlaceZero p C S K ⊓ U) F D ≤ W)
    (f : ∀ w, H w) {A : Submodule ℂ (H v)} (hA : A ∈ par v) {u : H v} (hu : u ∈ A)
    (hC : ∀ y ∈ A, AtTwo C (update f v y)) (hU : ∀ y ∈ A, p (update f v y) ∈ U)
    (hK : ∀ w ∈ S, w ≠ v → f w ∈ K w) : p (update f v u) ∈ W := by
  suffices A ⊓ D v ≤ W.comap (p.toLinearMap f v) from hstep f A hA this hu
  rintro y ⟨hy, hd⟩
  change p (update f v y) ∈ W
  apply hres
  refine mem_restricted (hC y hy) (hU y hy) ?_ ⟨v, hv, by simpa using hd⟩
  intro w hw
  by_cases h : w = v
  · subst w; simpa using hDK hd
  · rw [update_of_ne h]
    exact hK w hw h

/-- Remove the restrictions at `s` while keeping the factors in the local spaces `J`. -/
theorem remove_on_product (s : Finset V) (J : ∀ v, Submodule ℂ (H v))
    (hDK : ∀ v ∈ s, D v ≤ K v) (hcover : ∀ v ∈ s, ComponentCover (K v) (J v) (par v))
    (hstep : ∀ v ∈ s, RemoveAt p W v (D v) (par v))
    (h0 : ∀ f, (∀ v, f v ∈ J v) → (∀ v ∈ s, f v ∈ K v) → p f ∈ W) :
    ∀ f, (∀ v, f v ∈ J v) → p f ∈ W := by
  induction s using Finset.induction_on with
  | empty => exact fun f hf => h0 f hf (by simp)
  | @insert v s hv ih =>
    apply ih (fun w hw => hDK w (Finset.mem_insert_of_mem hw))
      (fun w hw => hcover w (Finset.mem_insert_of_mem hw))
      (fun w hw => hstep w (Finset.mem_insert_of_mem hw))
    intro f hf hk
    have hmem : v ∈ insert v s := Finset.mem_insert_self v s
    suffices J v ⊓ K v ≤ W.comap (p.toLinearMap f v) by
      have h := (hcover v hmem).remove (hDK v hmem) this (hstep v hmem f) (hf v)
      simpa [Submodule.mem_comap] using h
    rintro x ⟨hx, hxk⟩
    change p (update f v x) ∈ W
    apply h0
    · intro w
      by_cases h : w = v
      · subst w; simpa using hx
      · rw [update_of_ne h]
        exact hf w
    · intro w hw
      rcases Finset.mem_insert.mp hw with h | h
      · subst w; simpa using hxk
      · rw [update_of_ne (show w ≠ v from fun he => hv (he ▸ h))]
        exact hk w h

section Preserve

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Retain membership in `A` if the original factor belongs to it. -/
def retain (A : Submodule ℂ E) (x : E) : Submodule ℂ E := ⨅ (_ : x ∈ A), A

theorem mem_retain {A : Submodule ℂ E} {x y : E} : y ∈ retain A x ↔ (x ∈ A → y ∈ A) := by
  simp only [retain, Submodule.mem_iInf]

end Preserve

/-- The ordinary comparison on the two-place space, from its restriction to products
with superscript `0` at `s` and the local implication of Lemma 5.1(a). -/
theorem remove_twoPlace (s : Finset V)
    (hDK : ∀ v ∈ s, D v ≤ K v)
    (hcover : ∀ v ∈ s, ∀ x, ComponentCover (K v) (retain (C v) x) (par v))
    (hstep : ∀ v ∈ s, RemoveAt p W v (D v) (par v))
    (h0 : ∀ f, AtTwo C f → (∀ v ∈ s, f v ∈ K v) → p f ∈ W) : twoPlace p C ≤ W := by
  refine products_le.mpr ?_
  rintro f ⟨v, w, hvw, hv, hw⟩
  refine remove_on_product s (fun i => retain (C i) (f i)) hDK
    (fun i hi => hcover i hi (f i)) hstep ?_ f (fun i => mem_retain.mpr id)
  exact fun g hg => h0 g ⟨v, w, hvw, mem_retain.mp (hg v) hv, mem_retain.mp (hg w) hw⟩

/-- The quasisplit comparison, retaining a locally unstable factor as well as the
two cuspidal factors, including when the corresponding places overlap. -/
theorem remove_twoPlace_unstable [Fintype V] {S : V → Type*} [∀ v, AddCommGroup (S v)]
    [∀ v, Module ℂ (S v)] (σ : ∀ v, H v →ₗ[ℂ] S v) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
    (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun v => σ v (f v))) (s : Finset V)
    (hDK : ∀ v ∈ s, D v ≤ K v)
    (hcover : ∀ v ∈ s, ∀ x, ComponentCover (K v)
      (retain (C v) x ⊓ retain (LinearMap.ker (σ v)) x) (par v))
    (hstep : ∀ v ∈ s, RemoveAt p W v (D v) (par v))
    (h0 : ∀ f, AtTwo C f → p f ∈ LinearMap.ker q → (∀ v ∈ s, f v ∈ K v) → p f ∈ W) :
    twoPlace p C ⊓ LinearMap.ker q ≤ W := by
  rw [twoPlace_inf_ker p σ q hq C]
  refine products_le.mpr ?_
  rintro f ⟨⟨v, w, hvw, hv, hw⟩, u, hu⟩
  refine remove_on_product s (fun i => retain (C i) (f i) ⊓ retain (LinearMap.ker (σ i)) (f i))
    hDK (fun i hi => hcover i hi (f i)) hstep ?_ f (fun i => ⟨mem_retain.mpr id, mem_retain.mpr id⟩)
  intro g hg
  refine h0 g ⟨v, w, hvw, mem_retain.mp (hg v).1 hv, mem_retain.mp (hg w).1 hw⟩ ?_
  rw [LinearMap.mem_ker, hq]
  exact (PiTensorProduct.tprod ℂ).map_coord_zero u
    (LinearMap.mem_ker.mp (mem_retain.mp (hg u).2 (LinearMap.mem_ker.mpr hu)))

end Langlands.Stabilization.Ordinary.Spectral
