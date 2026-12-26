import Langlands.Endoscopy.Weighted.AlignedLie
import Langlands.Endoscopy.Weighted.DiagramLeviShiftProof
import Langlands.Endoscopy.Weighted.DiagramLieParameter

/-! # Regular and central vectors in geometrically aligned groups -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie GeometricLie LocalDuality Nonstandard CentralProjection Ngo
open DiagramLieCoverTorus
open scoped GroupScheme.Lie.FieldLie RationalLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G H M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F K)
private local instance : IsAffineHom ((𝔹).obj G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K)))

/-- The Lie map on the central summand in the cocharacter coordinates of the pinning. -/
def DiagramPinned.centralLieMap (g : DiagramPinned F K) :
    DiagramCenter K g.datum →ₗ[K] Additive (lieKernel g.group K) :=
  vec g.pin ∘ₗ diagramToralPoint g.datum K ∘ₗ (centralLattice g.datum).subtype.baseChange K

private theorem toral_central {k : Type} [Field k]
    {A : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom A.X.hom]
    (p : SplitPinning A) (ξ : lieKernel p.torus.toGrp k)
    (hz : ∀ i, (Lie.characterValue (p.rootDatum.root i) ξ.val : DualNumber k).snd = 0)
    (v : Additive (lieKernel A k)) : ⁅toralVector p ξ, v⁆ = 0 := by
  classical
  let := p.isConnectedReductive.smooth
  let W := weightSpace p.inclusion
  let B := LieAlgebra.ad k _ (toralVector p ξ)
  have hi := isInternal_weightSpace_of_isSplitTorus k A p.torus p.isSplitTorus p.inclusion
  have h : ⊤ ≤ LinearMap.ker B := by
    rw [← hi.submodule_iSup_eq_top]
    refine iSup_le fun χ => ?_
    by_cases hb : W χ = ⊥
    · change W χ ≤ _
      rw [hb]
      exact bot_le
    intro w hw
    change ⁅toralVector p ξ, w⁆ = 0
    rw [toral_bracket A p ξ χ w hw]
    by_cases hχ : χ = 0
    · subst χ
      obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
      rw [← he k ξ]
      simp [toralLinear]
    obtain ⟨i, rfl⟩ := p.isRootDatum.2.1 ▸ (show χ ∈ roots p.inclusion from ⟨hχ, hb⟩)
    rw [hz i, zero_smul]
  exact h (Submodule.mem_top (x := v))

theorem DiagramPinned.centralLieMap_lie (g : DiagramPinned F K) (y : DiagramCenter K g.datum)
    (v : Additive (lieKernel g.group K)) : ⁅g.centralLieMap y, v⁆ = 0 := by
  let x := diagramCentralVector g.pin y
  let t := tangent g.pin x
  have ht (i : g.datum.I) :
      (Lie.characterValue (g.datum.datum.root i) t.val : DualNumber K).snd = 0 :=
    (coord_tangent g.pin x _).trans (DiagramLeviShiftProof.centralVector_root g.pin y i)
  obtain ⟨w, rfl⟩ := (Lie.kernelBaseChangeLinearEquiv F K g.group K).surjective v
  change ⁅Lie.kernelBaseChangeLinearEquiv F K g.group K (toralVector g.pin.toSplitPinning t), _⁆ = 0
  rw [← Lie.kernelBaseChangeLinearEquiv_lie, toral_central g.pin.toSplitPinning t ht, map_zero]

/-- Regular toral coordinates give both nonvanishing discriminant and the
full centralizer condition over the ground field. -/
theorem regularTorus_of_toral [CharZero F] [IsAlgClosure F K] (d : GaloisPinningData F K G)
    {X : ToralPoint (pinningDatum d) K} (hr : ToralRegular X)
    {y : Space G} (hy : y ∈ stableToralClass d X) : RegularTorus y := by
  refine ⟨?_, (regularToralStabilizer d X hr y hy).1⟩
  obtain ⟨t, ht, u, hu⟩ := hy
  obtain ⟨x, hx, hunit⟩ := RegularToralStabilizerProof.exists_tangent_unit d hr ht
  have hn (i : d.toSplitPinning.rootIndex) : x (toralLinear K (d.toSplitPinning.rootDatum.root i)) ≠ 0 := by
    rw [hx, ht]
    exact hr i
  have he : algebraMap F K (lieDiscriminant F y) = x (rootDiscriminant K d.toSplitPinning.rootDatum).val := by
    rw [← discriminant_extend, ← discriminant_adjoint G K u, hu]
    exact (LeviDiscriminant.lieDiscriminant_lieEquiv (Lie.kernelBaseChangeLieEquiv F K G)
      (toralVector d.toSplitPinning t)).trans (discriminant_toral _ d.toSplitPinning hx hn)
  intro h
  rw [h, map_zero] at he
  exact hunit.ne_zero he.symm

namespace LeviPreimage.Aligned

variable [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom M.X.hom]
    {g : DiagramPinned F K} {i : M ⟶ g.group} {j : M ⟶ H}

theorem regular_of_toral [CharZero F] [IsAlgClosure F K] (a : Aligned K i j)
    {X : ToralPoint g.datum K} (hr : ToralRegular X) {y : Space M}
    (hy : Lie.targetMapLinear i F y ∈ stableToralClass g.pin X) :
    RegularTorus (Lie.targetMapLinear j F y) :=
  a.regular (IsConnectedReductive.of_fieldExtension (K := K) g.pin.isConnectedReductive) y
    (regularTorus_of_toral g.pin hr hy)

theorem central_of_toral (a : Aligned K i j) {w : DiagramCenter K g.datum} {y : Space M}
    (hy : IsDiagramCentralLie g.pin w (Lie.targetMapLinear i F y)) (z : Space H) :
    ⁅Lie.targetMapLinear j F y, z⁆ = 0 := by
  refine a.central y (fun v => ?_) z
  rw [DiagramLieCoverClass.central_eq hy]
  exact g.centralLieMap_lie w v

end LeviPreimage.Aligned
end Langlands.Endoscopy.Weighted
