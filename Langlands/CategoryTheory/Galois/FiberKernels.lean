import Langlands.CategoryTheory.Galois.RestrictionComparison

/-!
# Kernels of fibre actions in a Galois category

For a fibre functor `F` on a Galois category `C`, `fiberKernel F X` is the kernel of the action
of `Aut F` on `F.obj X`. This module records how these kernels behave:

* they are open subgroups of the profinite group `Aut F` (`isOpen_fiberKernel`);
* for a homomorphism `q` from `Aut F` to a finite group with open kernel and a normal subgroup
  `N` of the target, `q⁻¹(N)` is the kernel of the action on some fibre
  (`exists_fiberKernel_eq_comap`);
* the kernel of a binary coproduct is the intersection of the kernels
  (`fiberKernel_coprod`), and that of an initial object is `⊤`;
* an inclusion of kernels at one fibre functor holds at every other fibre functor
  (`fiberKernel_le_of_fiberKernel_le`): if `fiberKernel F E ≤ fiberKernel F X`, then `X` is a
  quotient of a coproduct of subobjects of powers of `E`
  (`Langlands.CategoryTheory.Galois.mem_of_fiberKernel_le`), and these operations preserve the
  inclusion of kernels at any fibre functor;
* a compactness statement (`exists_fiberKernel_comap_subset`): let `ψ` be a homomorphism from a
  compact group to `Aut F` such that the preimages under `ψ` of the fibre kernels are closed, and
  `P` a property of objects that holds for the initial object and is inherited by binary
  coproducts. If the intersection of the preimages under `ψ` of the kernels of all objects with
  `P` is contained in an open set `W`, then the preimage under `ψ` of the kernel of a single
  object with `P` is contained in `W`.
-/

open CategoryTheory Limits PreGaloisCategory

namespace Langlands.CategoryTheory.Galois

universe u₁ u₂ w

section PreGalois

variable {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F]

/-- The kernel of the action on the fibre of a binary coproduct is the intersection of the
kernels for the two summands. -/
theorem fiberKernel_coprod (X Y : C) :
    fiberKernel F (X ⨿ Y) = fiberKernel F X ⊓ fiberKernel F Y := by
  refine le_antisymm (fiberKernel_coprod_le F X Y) ?_
  have : Epi (coprod.desc (coprod.inl : X ⟶ X ⨿ Y) coprod.inr) := by
    rw [coprod.desc_inl_inr]
    infer_instance
  exact fiberKernel_inf_le_of_epi_coprodDesc F coprod.inl coprod.inr

/-- The fibre of an initial object is empty, so every automorphism acts trivially on it. -/
theorem fiberKernel_eq_top_of_isInitial {I : C} (hI : IsInitial I) : fiberKernel F I = ⊤ := by
  have : IsEmpty (F.obj I) := (initial_iff_fiber_empty F I).mp ⟨hI⟩
  exact eq_top_iff.mpr fun σ _ => (mem_fiberKernel_iff F).mpr fun x => isEmptyElim x

omit [PreGaloisCategory C] [FiberFunctor F] in
/-- The kernel of the action on a fibre is an open subgroup of `Aut F`: it is the finite
intersection of the stabilizers of the points of the fibre. -/
theorem isOpen_fiberKernel (X : C) : IsOpen (fiberKernel F X : Set (Aut F)) := by
  have h : (fiberKernel F X : Set (Aut F)) =
      ⋂ x : F.obj X, (MulAction.stabilizer (Aut F) x : Set (Aut F)) := by
    ext σ
    simp only [SetLike.mem_coe, mem_fiberKernel_iff, FixesFiber, Set.mem_iInter,
      MulAction.mem_stabilizer_iff]
  rw [h]
  exact isOpen_iInter_of_finite fun x => stabilizer_isOpen (Aut F) x

omit [PreGaloisCategory C] [FiberFunctor F] in
/-- The kernel of the action on a fibre is closed, being an open subgroup. -/
theorem isClosed_fiberKernel (X : C) : IsClosed (fiberKernel F X : Set (Aut F)) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_fiberKernel F X)

end PreGalois

section Galois

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F]

open scoped FintypeCatDiscrete in
/-- **Kernels pulled back from a finite quotient.** Let `q : Aut F →* Q` be a homomorphism to a
finite group whose kernel is open, and `N` a normal subgroup of `Q`. There is an object `X` whose
fibre kernel is `q⁻¹(N)`: Mathlib's equivalence between `C` and finite continuous `Aut F`-sets
(`PreGaloisCategory.functorToContAction`) realizes the finite set `Q ⧸ N`, on which `Aut F` acts
through `q` by left multiplication, as a fibre, and the kernel of that action is `q⁻¹(N)`. -/
theorem exists_fiberKernel_eq_comap {Q : Type w} [Group Q] [Finite Q] (q : Aut F →* Q)
    (hq : IsOpen (q.ker : Set (Aut F))) (N : Subgroup Q) [hN : N.Normal] :
    ∃ X : C, fiberKernel F X = N.comap q := by
  classical
  let : Fintype (Q ⧸ N) := Fintype.ofFinite _
  let : MulAction (Aut F) (Q ⧸ N) := MulAction.compHom _ q
  let U : OpenSubgroup (Aut F) := ⟨q.ker, hq⟩
  have hX : (Action.FintypeCat.ofMulAction (Aut F) (FintypeCat.of (Q ⧸ N))).IsContinuous := by
    refine Action.trivialOnSet_le_isContinuous U _ fun g hg => ?_
    have hg1 : q g = 1 := hg
    ext y
    let y' : Q ⧸ N := y
    change q g • y' = y'
    rw [hg1, one_smul]
  let A : ContAction FintypeCat (Aut F) := ⟨_, hX⟩
  let X := (functorToContAction F).objPreimage A
  let i := (functorToContAction F).objObjPreimageIso A
  let j := (ObjectProperty.ι _ ⋙ forget₂ (Action FintypeCat (Aut F)) FintypeCat).mapIso i
  let a : F.obj X → Q ⧸ N := fun x => j.hom x
  let b : Q ⧸ N → F.obj X := fun y => j.inv y
  have hji (x : F.obj X) : b (a x) = x := ConcreteCategory.congr_hom j.hom_inv_id x
  have hij (y : Q ⧸ N) : a (b y) = y := ConcreteCategory.congr_hom j.inv_hom_id y
  have hjeq (g : Aut F) (x : F.obj X) : a (g • x) = q g • a x :=
    ConcreteCategory.congr_hom (i.hom.hom.comm g) x
  refine ⟨X, ?_⟩
  ext σ
  rw [mem_fiberKernel_iff, Subgroup.mem_comap]
  constructor
  · intro h
    have h1 : q σ • (QuotientGroup.mk 1 : Q ⧸ N) = QuotientGroup.mk 1 := by
      rw [← hij (QuotientGroup.mk 1), ← hjeq, h]
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq] at h1
    simpa using h1
  · intro hσ x
    have ha : Function.Injective a := fun x y hxy => by rw [← hji x, hxy, hji]
    apply ha
    rw [hjeq]
    obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (a x)
    rw [← hτ, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
    have : τ⁻¹ * (q σ)⁻¹ * τ ∈ N := hN.conj_mem' _ (N.inv_mem hσ) τ
    simpa [mul_assoc] using this

end Galois

section Transfer

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F] (F' : C ⥤ FintypeCat.{w}) [FiberFunctor F']

/-- **Kernel inclusions at another fibre functor.** If every automorphism of `F` acting trivially
on `F.obj E` acts trivially on `F.obj X`, the same holds for every other fibre functor `F'`. The
property `Y ↦ fiberKernel F' E ≤ fiberKernel F' Y` holds for `E`, the terminal and initial
objects, and is inherited by binary products and coproducts, subobjects and quotients, so
`Langlands.CategoryTheory.Galois.mem_of_fiberKernel_le` applies. -/
theorem fiberKernel_le_of_fiberKernel_le {E X : C} (h : fiberKernel F E ≤ fiberKernel F X) :
    fiberKernel F' E ≤ fiberKernel F' X := by
  refine mem_of_fiberKernel_le (F := F) (fun Y => fiberKernel F' E ≤ fiberKernel F' Y)
    ?_ ?_ ?_ ?_ ?_ ?_ le_rfl h
  · rw [fiberKernel_eq_top_of_isTerminal F' terminalIsTerminal]
    exact le_top
  · intro X Y hX hY
    have : Mono (prod.lift (prod.fst : X ⨯ Y ⟶ X) prod.snd) := by
      rw [prod.lift_fst_snd]
      infer_instance
    exact (le_inf hX hY).trans (fiberKernel_inf_le_of_mono_prodLift F' prod.fst prod.snd)
  · rw [fiberKernel_eq_top_of_isInitial F' initialIsInitial]
    exact le_top
  · intro X Y hX hY
    rw [fiberKernel_coprod F' X Y]
    exact le_inf hX hY
  · intro X Y f _ hY
    have : Mono (prod.lift f f) := mono_of_mono_fac (prod.lift_fst f f)
    exact hY.trans ((le_inf le_rfl le_rfl).trans (fiberKernel_inf_le_of_mono_prodLift F' f f))
  · intro X Y f _ hX
    have : Epi (coprod.desc f f) := epi_of_epi_fac (coprod.inl_desc f f)
    exact hX.trans ((le_inf le_rfl le_rfl).trans (fiberKernel_inf_le_of_epi_coprodDesc F' f f))

end Transfer

section Compactness

variable {C : Type u₁} [Category.{u₂} C] [PreGaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F]

/-- The finite coproduct of a list of objects, built from the initial object by binary
coproducts. -/
noncomputable def listCoprod : List C → C
  | [] => ⊥_ C
  | X :: l => X ⨿ listCoprod l

/-- The kernel of the action on the fibre of `listCoprod l` is the intersection of the kernels
for the members of `l`. -/
theorem mem_fiberKernel_listCoprod_iff (l : List C) (σ : Aut F) :
    σ ∈ fiberKernel F (listCoprod l) ↔ ∀ X ∈ l, σ ∈ fiberKernel F X := by
  induction l with
  | nil =>
    simp only [listCoprod, List.not_mem_nil, false_imp_iff, imp_true_iff, iff_true]
    rw [fiberKernel_eq_top_of_isInitial F initialIsInitial]
    exact Subgroup.mem_top σ
  | cons X l ih =>
    rw [listCoprod, fiberKernel_coprod, Subgroup.mem_inf, ih, List.forall_mem_cons]

/-- A property inherited by binary coproducts and holding for the initial object holds for
`listCoprod l` when it holds for every member of `l`. -/
theorem listCoprod_mem (P : ObjectProperty C) (hinit : P (⊥_ C))
    (hcoprod : ∀ X Y : C, P X → P Y → P (X ⨿ Y)) (l : List C) (hl : ∀ X ∈ l, P X) :
    P (listCoprod l) := by
  induction l with
  | nil => exact hinit
  | cons X l ih =>
    rw [List.forall_mem_cons] at hl
    exact hcoprod X _ hl.1 (ih hl.2)

/-- **A single object from a compactness argument.** Let `ψ : G →* Aut F` be a homomorphism from
a compact group such that the preimage of every fibre kernel is closed, and let `P` be a property
holding for the initial object and inherited by binary coproducts. If every `g` with `ψ g` acting
trivially on the fibres of all objects with `P` lies in the open set `W`, there is a single
object `X` with `P` such that every `g` with `ψ g` acting trivially on `F.obj X` lies in `W`. -/
theorem exists_fiberKernel_comap_subset {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (ψ : G →* Aut F)
    (hψ : ∀ X : C, IsClosed (ψ ⁻¹' (fiberKernel F X : Set (Aut F))))
    (P : ObjectProperty C) (hinit : P (⊥_ C)) (hcoprod : ∀ X Y : C, P X → P Y → P (X ⨿ Y))
    {W : Set G} (hW : IsOpen W)
    (h : ∀ g : G, (∀ X : C, P X → ψ g ∈ fiberKernel F X) → g ∈ W) :
    ∃ X : C, P X ∧ ∀ g : G, ψ g ∈ fiberKernel F X → g ∈ W := by
  let ι := {X : C // P X}
  let t : ι → Set G := fun X => ψ ⁻¹' (fiberKernel F X.1 : Set (Aut F))
  have hs : IsCompact Wᶜ := hW.isClosed_compl.isCompact
  have hst : Disjoint Wᶜ (⋂ i, t i) := by
    refine Set.disjoint_left.mpr fun g hg ht => hg (h g fun X hX => ?_)
    exact Set.mem_iInter.mp ht ⟨X, hX⟩
  obtain ⟨u, hu⟩ := hs.elim_finite_subfamily_closed t (fun i => hψ i.1) hst
  refine ⟨listCoprod (u.toList.map Subtype.val), listCoprod_mem P hinit hcoprod _ ?_, ?_⟩
  · intro X hX
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hX
    exact i.2
  · intro g hg
    by_contra hgW
    refine Set.disjoint_left.mp hu hgW (Set.mem_iInter₂.mpr fun i hi => ?_)
    exact (mem_fiberKernel_listCoprod_iff F _ (ψ g)).mp hg i.1
      (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)

end Compactness

end Langlands.CategoryTheory.Galois
