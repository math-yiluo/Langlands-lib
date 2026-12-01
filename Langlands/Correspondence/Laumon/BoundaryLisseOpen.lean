import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.BoundaryLisseExtension
import Langlands.Correspondence.Laumon.DirectImageOpenRestriction

noncomputable section

universe u

open CategoryTheory Limits PreGaloisCategory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.WeilGroup AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.FiniteEtale
  AlgebraicGeometry.ProEtale AlgebraicGeometry.WeilSheaf

variable {K : Type u} [Field K] [Finite K] {C U : Scheme.{u}} [C.Over (Spec (.of K))]
  [U.Over (Spec (.of K))] [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [Smooth (C ↘ Spec (.of K))]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [Nonempty U] [j.IsOver (Spec (.of K))]
  {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]

set_option backward.isDefEq.respectTransparency false in
/-- Let `j : U ⟶ C` be a nonempty open of a smooth geometrically connected curve over a finite
field, `F` a lisse Weil sheaf on `U` and `x` a closed point of `C` outside `U`. If the geometric
stalk of `j_* F` at `x` has the dimension of the geometric stalk of `F` at a closed point `y` of
`U`, then `j_* F` is lisse on the open `U ∪ {x}` of `C`. -/
theorem exists_isLisse_upperStar_directImage_of_finrank_eq {F : WeilSheaf K l U}
    (hF : F.IsLisse) (y : U.finitePoints) (x : C.finitePoints) (hx : x.1 ∉ Set.range j.base)
    (heq : Module.finrank (PadicAlgCl l) (((directImage j).obj F).stalk x).carrier =
      Module.finrank (PadicAlgCl l) (F.stalk y).carrier) :
    ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of K))) (ι : W ⟶ C) (_ : IsOpenImmersion ι)
      (_ : ι.IsOver (Spec (.of K))), x.1 ∈ Set.range ι.base ∧
      (∀ w, ι.base w ∈ Set.range j.base ∨ ι.base w = x.1) ∧
      ((upperStar ι).obj ((directImage j).obj F)).IsLisse := by
  classical
  obtain ⟨G, hG, ⟨e⟩⟩ := (finrank_stalk_directImage_le_of_isLisse j hF y x hx).2 heq
  set_option linter.style.haveILetI false in
  letI instW : (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme.Over (Spec (.of K)) :=
    ⟨(boundaryOpen (p := C ↘ Spec (.of K)) j x.1).ι ≫ C ↘ Spec (.of K)⟩
  haveI hφk : (toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1).IsOver (Spec (.of K)) :=
    ⟨toBoundaryOpen_comp_over j x.1⟩
  haveI instι : (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).ι.IsOver (Spec (.of K)) := ⟨rfl⟩
  haveI hWf : LocallyOfFiniteType
      ((boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType
      ((boundaryOpen (p := C ↘ Spec (.of K)) j x.1).ι ≫ C ↘ Spec (.of K)))
  have hkV : toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1 ≫
      (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme ↘ Spec (.of K) =
        U ↘ Spec (.of K) := toBoundaryOpen_comp_over j x.1
  have hφo : IsOpenImmersion (toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1) :=
    inferInstanceAs (IsOpenImmersion (toComplOpens _ _ _ _ _))
  have hWs : SmoothOfRelativeDimension 1
      ((boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme ↘ Spec (.of K)) :=
    (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1)
      ((boundaryOpen (p := C ↘ Spec (.of K)) j x.1).ι ≫ C ↘ Spec (.of K)))
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of K))
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of K))
  have : CompactSpace (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme :=
    ProEtale.compactSpace_of_isOpenImmersion (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).ι
  have hjU : j ≫ C ↘ Spec (.of K) = U ↘ Spec (.of K) := comp_over j _
  have : QuasiCompact (U ↘ Spec (.of K)) := hjU ▸ inferInstance
  have hφq : QuasiCompact (toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1) := by
    have : QuasiCompact (toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1 ≫
        (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme ↘ Spec (.of K)) := by
      rw [hkV]; infer_instance
    exact QuasiCompact.of_comp _
      ((boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme ↘ Spec (.of K))
  have hkι : toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1 ≫
      (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).ι = j := by
    simp only [toBoundaryOpen_eq]
    exact IsOpenImmersion.lift_fac _ _ _
  have : Nonempty (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme :=
    ⟨(toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1).base (Nonempty.some inferInstance)⟩
  have : IrreducibleSpace (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme := by
    obtain ⟨c⟩ := (inferInstance : Nonempty (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).toScheme)
    have hirr : IsIrreducible ((boundaryOpen (p := C ↘ Spec (.of K)) j x.1) : Set C) :=
      ⟨⟨_, c.2⟩, (IrreducibleSpace.isIrreducible_univ C).isPreirreducible.open_subset
        (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).isOpen (Set.subset_univ _)⟩
    exact Subtype.irreducibleSpace hirr
  have hkd : Dense (Set.range (toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1).base) :=
    (toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1).isOpenEmbedding.isOpen_range.dense
      (Set.range_nonempty _)
  have hιo : IsOpenImmersion (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).ι := inferInstance
  exact exists_isLisse_upperStar_directImage_of_factorization j
    (toBoundaryOpen (p := C ↘ Spec (.of K)) j x.1) (boundaryOpen (p := C ↘ Spec (.of K)) j x.1).ι
    (hW := instW) (hWf := hWf) (hWs := hWs) (hφo := hφo) (hφq := hφq) (hφk := hφk) (hψo := hιo)
    (hψk := instι) hkι hkd hG e x.1
    (by rw [Scheme.Opens.range_ι]; exact (mem_boundaryOpen_iff j).2 (Or.inr rfl))
    (fun w ↦ (mem_boundaryOpen_iff j).1 w.2)

end Langlands.Henniart.Laumon
