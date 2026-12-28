import Langlands.Endoscopy.Weighted.DiagramEndoscopicCut

/-! # Nonzero torus weights in the tangent space of a fixed group -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open GroupScheme

variable {K : Type} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of K))}

/-- The nonzero character weights with a nonzero tangent vector fixed by `a`,
expressed as integral linear forms on the cocharacters of `S`. -/
def diagramFixedWeights (i : S.toGrp ⟶ G) (a : G ⟶ G) :
    Set (Module.Dual ℤ (cocharacterLattice S)) :=
  latticePairing S '' {χ | χ ≠ 0 ∧ ∃ x : Additive (lieKernel G K), x ≠ 0 ∧
    x ∈ weightSpace i χ ∧ Lie.targetMapLinear a K x = x}

namespace DiagramFixedWeights

variable {a : Aut G} {p : H ⟶ G} (hp : IsConnectedFixed a p) (j : S.toGrp ⟶ H)

include hp in
theorem mem_iff (χ : characterLattice S) : χ ∈ roots j ↔
    χ ≠ 0 ∧ ∃ x : Additive (lieKernel G K), x ≠ 0 ∧ x ∈ weightSpace (j ≫ p) χ ∧
      Lie.targetMapLinear a.asIso.hom K x = x := by
  have : Mono p.hom.hom := hp.mono_hom
  have hr (x : Additive (lieKernel G K)) : Lie.targetMapLinear a.asIso.hom K x = x ↔
      x ∈ LinearMap.range (Lie.targetMapLinear p K) := by
    rw [← DiagramEndoscopicCut.fixed_range hp, lie_endomorphismFixedSubgroup,
      LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, eq_comm]
  constructor
  · intro h
    obtain ⟨y, hy, hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
    refine ⟨h.1, _, ?_, lieKernelHomLinear_mem_weightSpace p j χ hy, (hr _).mpr ⟨y, rfl⟩⟩
    exact fun he => hy' (Lie.targetMapLinear_injective p _ (he.trans (map_zero _).symm))
  · rintro ⟨h, x, hx, hw, hf⟩
    obtain ⟨y, rfl⟩ := (hr _).mp hf
    have hy := (lieKernelHomLinear_mem_weightSpace_iff p j χ y).mp hw
    refine ⟨h, fun hz => hx ?_⟩
    rw [hz, Submodule.mem_bot] at hy
    rw [hy, map_zero]

include hp in
theorem root_range {I : Type} {R : RootDatum I (characterLattice S) (cocharacterLattice S)}
    (hR : IsRootDatumOf j R) :
    Set.range R.root' = diagramFixedWeights (j ≫ p) a.asIso.hom := by
  unfold diagramFixedWeights
  have hh := Set.ext (mem_iff hp j)
  rw [← hh, ← hR.2.1, ← hR.1]
  change Set.range (R.toLinearMap ∘ R.root) = R.toLinearMap '' Set.range R.root
  exact Set.range_comp _ _

/-- Carry the torus and automorphism through the same inner change of coordinates. -/
theorem conjugate {i i' : S.toGrp ⟶ G} {a b : G ⟶ G} (e : G ≅ G)
    (hi : i ≫ e.hom = i') (ha : a ≫ e.hom = e.hom ≫ b) :
    diagramFixedWeights i a = diagramFixedWeights i' b := by
  have forward {i i' : S.toGrp ⟶ G} {a b : G ⟶ G} (e : G ≅ G)
      (hi : i ≫ e.hom = i') (ha : a ≫ e.hom = e.hom ≫ b) :
      diagramFixedWeights i a ⊆ diagramFixedWeights i' b := by
    rintro _ ⟨χ, ⟨hχ, x, hx, hw, hf⟩, rfl⟩
    refine ⟨χ, ⟨hχ, Lie.targetMapLinear e.hom K x, ?_, ?_, ?_⟩, rfl⟩
    · have : IsIso e.hom.hom.hom := by
        change IsIso ((Grp.forget _).mapIso e).hom
        infer_instance
      exact fun he => hx (Lie.targetMapLinear_injective e.hom _ (he.trans (map_zero _).symm))
    · rw [← hi]
      exact lieKernelHomLinear_mem_weightSpace e.hom i χ hw
    · have he := congrArg (fun f => Lie.targetMapLinear f K x) ha
      rw [Lie.targetMapLinear_comp, Lie.targetMapLinear_comp, LinearMap.comp_apply,
        LinearMap.comp_apply, hf] at he
      exact he.symm
  refine Set.Subset.antisymm (forward e hi ha) (forward e.symm ?_ ?_)
  · rw [Iso.symm_hom, Iso.comp_inv_eq, hi]
  · rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ha, Iso.inv_hom_id_assoc]

end DiagramFixedWeights
end Langlands.Endoscopy.Weighted
