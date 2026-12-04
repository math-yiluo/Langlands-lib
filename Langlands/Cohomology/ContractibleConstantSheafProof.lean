import Langlands.Cohomology.ContractibleConstantSheaf
import Langlands.Cohomology.ContractibleAcyclicity
import Langlands.Topology.FiniteLocallyConstantSheaf

/-! # Acyclicity of constant module sheaves on contractible spaces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace Langlands.Cohomology.ContractibleConstantSheafProof

open Langlands.Sheaf

variable (X : TopCat.{u}) (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- The constant functions, as global sections of the sheaf of locally constant functions. -/
def constants : M ⟶ (LocallyConstantFunctions.sheaf X R M).obj.obj (op ⊤) :=
  ModuleCat.ofHom
    { toFun := fun m => LocallyConstant.const _ m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- At every point, the composite of `constants` with the germ map is bijective: the germ of
the constant function `m` determines `m`, and every germ of a locally constant function is the
germ of a constant function. -/
theorem bijective_constants_germ (z : X) :
    Function.Bijective (constants X R M ≫
      (LocallyConstantFunctions.sheaf X R M).presheaf.Γgerm z) := by
  let F := (LocallyConstantFunctions.sheaf X R M).presheaf
  constructor
  · intro m m' h
    change F.germ ⊤ z trivial (constants X R M m) = F.germ ⊤ z trivial (constants X R M m') at h
    obtain ⟨W, hzW, iU, iV, e⟩ := F.germ_eq (U := ⊤) (V := ⊤) z trivial trivial _ _ h
    exact congrArg (fun s : LocallyConstant W M => s ⟨z, hzW⟩) e
  · intro t
    obtain ⟨U, hzU, s, rfl⟩ := F.exists_germ_eq t
    let s' : LocallyConstant U M := s
    let m : M := s' ⟨z, hzU⟩
    have hopen : IsOpen {y : U | s' y = m} := s'.isLocallyConstant.isOpen_fiber m
    let W : Opens X :=
      ⟨Subtype.val '' {y : U | s' y = m}, U.isOpen.isOpenMap_subtype_val _ hopen⟩
    have hzW : z ∈ W := ⟨⟨z, hzU⟩, rfl, rfl⟩
    have hWU : W ≤ U := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    refine ⟨m, ?_⟩
    change F.germ ⊤ z trivial (constants X R M m) = F.germ U z hzU s
    refine F.germ_ext W hzW (homOfLE le_top) (homOfLE hWU) ?_
    refine LocallyConstant.ext fun y => ?_
    obtain ⟨y', hy', hyy⟩ := y.2
    have hy : (⟨y.1, hWU y.2⟩ : U) = y' := Subtype.ext hyy.symm
    change m = s' ⟨y.1, hWU y.2⟩
    rw [hy]
    exact hy'.symm

/-- The sheaf of locally constant `M`-valued functions is the constant sheaf with value `M`. -/
theorem nonempty_iso :
    Nonempty (LocallyConstantFunctions.sheaf X R M ≅
      (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj M) :=
  TopCat.Sheaf.nonempty_iso_constantSheaf M _ (constants X R M) (bijective_constants_germ X R M)

end Langlands.Cohomology.ContractibleConstantSheafProof

namespace Langlands.Cohomology

/-- On a contractible, strongly locally contractible paracompact Hausdorff space, a constant
module sheaf has vanishing ordinary cohomology in every positive degree. -/
theorem contractibleConstantSheafAcyclicity : ContractibleConstantSheafAcyclicityStatement.{u} := by
  intro X _ _ _ _ R _ M n
  obtain ⟨e⟩ := ContractibleConstantSheafProof.nonempty_iso X R M
  exact (TopologicalDerivedSections.isZero_ordinaryCohomology_of_contractible
    (X := X) (R := R) (M := M) n).of_iso
      ((TopologicalDerivedSections.ordinaryCohomology X R (n + 1)).mapIso e.symm)

end Langlands.Cohomology
