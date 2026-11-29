import Langlands.CategoryTheory.Galois.FiberActionKernel
import Mathlib.CategoryTheory.Galois.Full
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Objects whose fibre kernel contains the kernel of a given object

Let `C` be a Galois category with fibre functor `F`, and let `P` be a property of objects closed
under the finite operations: it holds for the terminal and the initial object and is inherited
by binary products, binary coproducts, subobjects and quotients. This module proves that if `E`
has `P` and every automorphism of `F` acting trivially on `F.obj E` acts trivially on `F.obj X`,
then `X` has `P` (`mem_of_fiberKernel_le`).

Along the way it records two facts about the fibre functor:

* an `Aut F`-equivariant map of fibres is the image of a morphism
  (`exists_map_eq_of_smul_comm`, from Mathlib's fullness of `functorToAction F`);
* for a connected `A`, a point `a` of `F.obj A` and a point `x` of `F.obj X` fixed by the
  stabilizer of `a`, some morphism `A ⟶ X` sends `a` to `x` (`exists_map_eq_of_stabilizer_le`).
-/

open CategoryTheory Limits PreGaloisCategory

namespace Langlands.CategoryTheory.Galois

universe u₁ u₂ w

attribute [local instance] FintypeCat.fintype

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F]

/-- A map of fibres commuting with the action of `Aut F` is the image of a morphism. -/
theorem exists_map_eq_of_smul_comm {X Y : C} (φ : F.obj X → F.obj Y)
    (hφ : ∀ (σ : Aut F) (x : F.obj X), φ (σ • x) = σ • φ x) :
    ∃ f : X ⟶ Y, ∀ x, F.map f x = φ x := by
  let u : (functorToAction F).obj X ⟶ (functorToAction F).obj Y :=
    { hom := FintypeCat.homMk φ
      comm := fun σ => by
        ext x
        exact hφ σ x }
  obtain ⟨f, hf⟩ := (functorToAction F).map_surjective u
  refine ⟨f, fun x => ?_⟩
  have h := congrArg (fun g => g.hom) hf
  simp only [functorToAction_map] at h
  rw [h]
  rfl

/-- For a connected `A`, a point `a` of `F.obj A` and a point `x` of `F.obj X` fixed by every
automorphism of `F` fixing `a`, some morphism `A ⟶ X` sends `a` to `x`. -/
theorem exists_map_eq_of_stabilizer_le {A X : C} [IsConnected A] (a : F.obj A) (x : F.obj X)
    (h : ∀ σ : Aut F, σ • a = a → σ • x = x) : ∃ f : A ⟶ X, F.map f a = x := by
  choose g hg using fun z : F.obj A => MulAction.exists_smul_eq (Aut F) a z
  obtain ⟨f, hf⟩ := exists_map_eq_of_smul_comm F (fun z => g z • x) (by
    intro σ z
    have h1 : ((σ * g z)⁻¹ * g (σ • z)) • a = a := by
      rw [mul_smul, hg, inv_smul_eq_iff, mul_smul, hg]
    calc g (σ • z) • x = (σ * g z) • (((σ * g z)⁻¹ * g (σ • z)) • x) := by
          rw [smul_smul, mul_inv_cancel_left]
      _ = σ • g z • x := by rw [h _ h1, mul_smul])
  exact ⟨f, (hf a).trans (h _ (hg a))⟩

/-- A morphism that is surjective on fibres is an epimorphism. -/
theorem epi_of_surjective_map {X Y : C} (f : X ⟶ Y) (hf : Function.Surjective (F.map f)) :
    Epi f := by
  have : Epi (F.map f) := ConcreteCategory.surjective_le_epimorphisms FintypeCat _ hf
  exact F.epi_of_epi_map this

variable {F}

/-- The automorphisms of `F` fixing the image in `F.obj (E ⨯ Y)` of a pair `(e, y)` are those
fixing `e` and `y`. -/
theorem smul_fiberBinaryProductEquiv_symm_eq_iff {E Y : C} (e : F.obj E) (y : F.obj Y)
    (σ : Aut F) :
    σ • (fiberBinaryProductEquiv F E Y).symm (e, y) = (fiberBinaryProductEquiv F E Y).symm (e, y) ↔
      σ • e = e ∧ σ • y = y := by
  rw [← (fiberBinaryProductEquiv F E Y).injective.eq_iff, Equiv.apply_symm_apply,
    fiberBinaryProductEquiv_apply, ← mulAction_naturality, ← mulAction_naturality,
    fiberBinaryProductEquiv_symm_fst_apply, fiberBinaryProductEquiv_symm_snd_apply, Prod.mk.injEq]

/-- **Points with prescribed stabilizer in powers.** If `P` holds for the terminal object and is
inherited by binary products, then for every object `E` with `P` and every list `l` of points of
`F.obj E` there is an object `Y` with `P` (a power of `E`) and a point `y` of `F.obj Y` fixed by
exactly the automorphisms fixing every member of `l`. -/
theorem exists_point_smul_eq_iff (P : ObjectProperty C) (hterm : P (⊤_ C))
    (hprod : ∀ X Y : C, P X → P Y → P (X ⨯ Y)) {E : C} (hE : P E) (l : List (F.obj E)) :
    ∃ (Y : C) (y : F.obj Y), P Y ∧ ∀ σ : Aut F, σ • y = y ↔ ∀ e ∈ l, σ • e = e := by
  induction l with
  | nil =>
    have hT : IsTerminal (F.obj (⊤_ C)) := terminalIsTerminal.isTerminalObj F
    refine ⟨⊤_ C, hT.from (FintypeCat.of PUnit.{w + 1}) PUnit.unit, hterm, fun σ => ?_⟩
    simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, iff_true]
    exact fixesFiber_of_isTerminal F terminalIsTerminal σ _
  | cons e l ih =>
    obtain ⟨Y, y, hY, hy⟩ := ih
    refine ⟨E ⨯ Y, (fiberBinaryProductEquiv F E Y).symm (e, y), hprod E Y hE hY, fun σ => ?_⟩
    rw [smul_fiberBinaryProductEquiv_symm_eq_iff, hy, List.forall_mem_cons]

omit [GaloisCategory C] [FiberFunctor F] in
/-- **Coproducts of copies of one object.** Let `C` be a category with an initial object and
binary coproducts and `F : C ⥤ FintypeCat` any functor. Suppose `P` holds for the initial object
and is inherited by binary coproducts, `O` has `P`, and every point of `F.obj X` (not only the
members of the list below) is the image of a fixed point `o` of `F.obj O` under some morphism
`O ⟶ X`. Then for every list `m` of points of `F.obj X` there is an object `Z` with `P` (a
coproduct of copies of `O`) and a morphism `Z ⟶ X` whose image on fibres contains every member
of `m`. -/
theorem exists_hom_range_fiber [HasInitial C] [HasBinaryCoproducts C] (P : ObjectProperty C)
    (hinit : P (⊥_ C))
    (hcoprod : ∀ X Y : C, P X → P Y → P (X ⨿ Y)) {O X : C} (hO : P O) (o : F.obj O)
    (hmap : ∀ x : F.obj X, ∃ f : O ⟶ X, F.map f o = x) (m : List (F.obj X)) :
    ∃ (Z : C) (g : Z ⟶ X), P Z ∧ ∀ x ∈ m, x ∈ Set.range (F.map g) := by
  induction m with
  | nil => exact ⟨⊥_ C, initial.to X, hinit, fun x hx => absurd hx List.not_mem_nil⟩
  | cons x m ih =>
    obtain ⟨Z, g, hZ, hg⟩ := ih
    obtain ⟨f, hf⟩ := hmap x
    refine ⟨O ⨿ Z, coprod.desc f g, hcoprod O Z hO hZ, ?_⟩
    rw [List.forall_mem_cons]
    refine ⟨⟨F.map coprod.inl o, ?_⟩, fun x' hx' => ?_⟩
    · rw [← ConcreteCategory.comp_apply, ← F.map_comp, coprod.inl_desc, hf]
    · obtain ⟨z, rfl⟩ := hg x' hx'
      exact ⟨F.map coprod.inr z, by rw [← ConcreteCategory.comp_apply, ← F.map_comp, coprod.inr_desc]⟩

/-- **Objects dominated by the kernel of a given object.** Let `P` be a property of objects of a
Galois category holding for the terminal and the initial object and inherited by binary
products, binary coproducts, subobjects and quotients. If `E` has `P` and every automorphism of
the fibre functor acting trivially on `F.obj E` acts trivially on `F.obj X`, then `X` has `P`:
`X` is a quotient of a coproduct of copies of a connected subobject of a power of `E`. -/
theorem mem_of_fiberKernel_le (P : ObjectProperty C) (hterm : P (⊤_ C))
    (hprod : ∀ X Y : C, P X → P Y → P (X ⨯ Y)) (hinit : P (⊥_ C))
    (hcoprod : ∀ X Y : C, P X → P Y → P (X ⨿ Y))
    (hmono : ∀ {X Y : C} (f : X ⟶ Y) [Mono f], P Y → P X)
    (hepi : ∀ {X Y : C} (f : X ⟶ Y) [Epi f], P X → P Y)
    {E X : C} (hE : P E) (hEX : fiberKernel F E ≤ fiberKernel F X) : P X := by
  obtain ⟨Y, y, hY, hy⟩ := exists_point_smul_eq_iff P hterm hprod hE
    (Finset.univ : Finset (F.obj E)).toList
  obtain ⟨O, i, o, hio, hOc, hi⟩ := fiber_in_connected_component F Y y
  have hO : P O := hmono i hY
  have hmap (x : F.obj X) : ∃ f : O ⟶ X, F.map f o = x := by
    refine exists_map_eq_of_stabilizer_le F o x fun σ hσ => ?_
    have hσy : σ • y = y := by rw [← hio, mulAction_naturality, hσ]
    have hσE : σ ∈ fiberKernel F E := (mem_fiberKernel_iff F).mpr fun e =>
      (hy σ).mp hσy e (Finset.mem_toList.mpr (Finset.mem_univ e))
    exact (mem_fiberKernel_iff F).mp (hEX hσE) x
  obtain ⟨Z, g, hZ, hg⟩ := exists_hom_range_fiber P hinit hcoprod hO o hmap
    (Finset.univ : Finset (F.obj X)).toList
  have : Epi g := epi_of_surjective_map F g fun x =>
    hg x (Finset.mem_toList.mpr (Finset.mem_univ x))
  exact hepi g hZ

end Langlands.CategoryTheory.Galois
