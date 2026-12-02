import Langlands.GroupScheme.Reductive.SplitRootKernelCenterStatement
import Langlands.GroupScheme.Rational.SplitTorusKernelCentralityProof
import Langlands.GroupScheme.Reductive.CenterInMaximalTorus
import Langlands.GroupScheme.Reductive.SplitSemisimpleRootSpanSufficiency
import Langlands.GroupScheme.Reductive.RootKernelCenter

/-! # Proof: the centre of a split reductive group is the common kernel of its roots -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

/-- The centre of a split connected reductive group over a field is the common kernel of its
roots (Conrad, *Reductive group schemes*, Theorem 3.3.4). The roots are the coordinates of a
homomorphism `f` from `T` to a split torus with one coordinate for each root. The kernel of `f`
is central by `isCentral_kernelι_comp_of_roots_comapHom`. Conversely, a central point lies in
the image of this kernel: by `SubgroupFunctor.le_range_of_all_spectrum_tests` it suffices to
test affine schemes, where `centerInMaximalTorus` puts the point in `T` and
`pointCharacters_root_eq_one_of_isCentral` makes every root trivial on it. -/
theorem splitRootKernelCenter : SplitRootKernelCenterStatement.{u} := by
  intro k _ G _ T i hG hT hi U g
  classical
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  -- The finite set of roots, as an index type, and the split torus with one coordinate per root.
  let J := {α : characterLattice T // α ∈ roots i}
  have hfin : (roots i).Finite := by
    rw [← relativeRoots_eq_roots]
    exact hT.finite_relativeRoots i
  have : Finite J := hfin.to_subtype
  let := Fintype.ofFinite J
  let Q := splitTorus.commGroupScheme (Spec (CommRingCat.of k)) J
  have hQ : IsSplitTorus Q.toGrp := ⟨J, inferInstance, ⟨Iso.refl _⟩⟩
  let w : characterLattice Q →+ characterLattice T :=
    (Fintype.linearCombination ℤ (fun j : J => (j : characterLattice T))).toAddMonoidHom.comp
      (splitTorus.characterLatticeEquiv k J).toAddMonoidHom
  let ρ : T ⟶ Q := hQ.homOfCharacterMap w
  let f : T.toGrp ⟶ Q.toGrp := CommGroupScheme.groupHom ρ
  -- Every root is pulled back from a coordinate of `f`.
  have hρ : ∀ j : J,
      ρ ≫ (splitTorus.characterLatticeEquiv k J).symm (Pi.single j 1) = j.val := by
    intro j
    rw [hQ.homOfCharacterMap_comp]
    change (Fintype.linearCombination ℤ fun j : J => (j : characterLattice T))
      ((splitTorus.characterLatticeEquiv k J)
        ((splitTorus.characterLatticeEquiv k J).symm (Pi.single j 1))) = j.val
    rw [AddEquiv.apply_symm_apply, Fintype.linearCombination_apply_single, one_smul]
  have hroots : ∀ α ∈ roots i, ∃ ψ : characterLattice Q,
      α = characterLattice.comapHom f ψ :=
    fun α hα => ⟨(splitTorus.characterLatticeEquiv k J).symm (Pi.single ⟨α, hα⟩ 1),
      (hρ ⟨α, hα⟩).symm⟩
  -- Every pulled-back character lies in the span of the roots.
  have hspan : ∀ ψ : characterLattice Q,
      characterLattice.comapHom f ψ ∈ AddSubgroup.closure (roots i) := by
    intro ψ
    change ρ ≫ ψ ∈ AddSubgroup.closure (roots i)
    rw [hQ.homOfCharacterMap_comp]
    change (Fintype.linearCombination ℤ fun j : J => (j : characterLattice T))
      ((splitTorus.characterLatticeEquiv k J) ψ) ∈ AddSubgroup.closure (roots i)
    rw [Fintype.linearCombination_apply]
    exact AddSubgroup.sum_mem _ fun j _ =>
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure j.property) _
  -- The kernel of `f` maps centrally into `G`.
  have hcent : IsCentral (kernelι f ≫ i) :=
    isCentral_kernelι_comp_of_roots_comapHom hT hQ i f hroots
  -- A point of `T` at which every root is trivial lies in the kernel of `f`.
  have hker : ∀ (V : Over (Spec (CommRingCat.of k))) (t : V ⟶ T.X),
      (∀ α ∈ roots i, characterLattice.pointCharacters T V t (.ofAdd α) = 1) →
        t ≫ f.hom.hom = 1 := by
    intro V t ht
    have hcl : ∀ b ∈ AddSubgroup.closure (roots i),
        characterLattice.pointCharacters T V t (.ofAdd b) = 1 := by
      intro b hb
      induction hb using AddSubgroup.closure_induction with
      | mem x hx => exact ht x hx
      | zero => exact map_one _
      | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, one_mul]
      | neg x _ hx => rw [ofAdd_neg, map_inv, hx, inv_one]
    apply (characterLattice.pointCharactersEquiv Q hQ V).injective
    apply MonoidHom.ext
    intro b
    change characterLattice.pointCharacters Q V (t ≫ f.hom.hom) (.ofAdd b.toAdd) =
      characterLattice.pointCharacters Q V 1 (.ofAdd b.toAdd)
    rw [map_one, characterLattice.pointCharacters_comp_hom]
    exact hcl _ (hspan b.toAdd)
  -- Every root is trivial at a point of the kernel of `f`.
  have hval : ∀ (V : Over (Spec (CommRingCat.of k))) (c : V ⟶ (kernel f).X),
      ∀ α ∈ roots i,
        characterLattice.pointCharacters T V (c ≫ (kernelι f).hom.hom) (.ofAdd α) = 1 := by
    intro V c α hα
    obtain ⟨ψ, rfl⟩ := hroots α hα
    rw [← characterLattice.pointCharacters_comp_hom]
    have hc : (c ≫ (kernelι f).hom.hom) ≫ f.hom.hom = 1 := (kernelPointsEquiv f V c).property
    rw [hc, map_one]
    rfl
  -- The centre lies in the image of the kernel of `f`.
  have : Mono i.hom.hom := by
    have : IsClosedImmersion i.hom.hom.left := hi.2.1
    exact Over.mono_of_mono_left _
  have : Mono (kernelι f ≫ i).hom.hom := by
    change Mono ((kernelι f).hom.hom ≫ i.hom.hom)
    infer_instance
  have hle : center G ≤ SubgroupFunctor.range (kernelι f ≫ i) := by
    apply SubgroupFunctor.le_range_of_all_spectrum_tests
    intro A a x hx
    have : IsAffine (Over.mk a).left := inferInstanceAs (IsAffine (Spec A))
    let C := centerInMaximalTorus hG i hi
    have hxC : x ∈ (SubgroupFunctor.range (CommGroupScheme.groupHom C.torusMap ≫ i)).carrier
        (Over.mk a) := by
      rw [C.isCenter.2]
      exact hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hxC
    let t := y ≫ (CommGroupScheme.groupHom C.torusMap).hom.hom
    have ht : t ≫ f.hom.hom = 1 := hker _ t fun α hα =>
      pointCharacters_root_eq_one_of_isCentral i (CommGroupScheme.groupHom C.torusMap)
        C.isCenter.isCentral (Over.mk a) y hα
    refine SubgroupFunctor.mem_range.mpr ⟨(kernelPointsEquiv f _).symm ⟨t, ht⟩, ?_⟩
    have hcomp : (kernelPointsEquiv f _).symm ⟨t, ht⟩ ≫ (kernelι f).hom.hom = t := by
      rw [← kernelPointsEquiv_val, MulEquiv.apply_symm_apply]
    change (kernelPointsEquiv f _).symm ⟨t, ht⟩ ≫ (kernelι f).hom.hom ≫ i.hom.hom = _
    rw [← Category.assoc, hcomp]
    rfl
  constructor
  · intro hg
    obtain ⟨c, rfl⟩ := SubgroupFunctor.mem_range.mp (hle U hg)
    exact ⟨c ≫ (kernelι f).hom.hom, by rw [Category.assoc]; rfl, hval U c⟩
  · rintro ⟨t, rfl, ht⟩
    have h1 := hker U t ht
    have hcomp : (kernelPointsEquiv f U).symm ⟨t, h1⟩ ≫ (kernelι f).hom.hom = t := by
      rw [← kernelPointsEquiv_val, MulEquiv.apply_symm_apply]
    have hc := hcent U ((kernelPointsEquiv f U).symm ⟨t, h1⟩)
    change (kernelPointsEquiv f U).symm ⟨t, h1⟩ ≫ (kernelι f).hom.hom ≫ i.hom.hom ∈ _ at hc
    rwa [← Category.assoc, hcomp] at hc

end Langlands.GroupScheme
