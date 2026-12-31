import Langlands.Stabilization.Local.WeightedPadic.NestedTwistedCocharacter
import Langlands.Endoscopy.SimultaneousTransfer.LeviCentralizer
import Langlands.GroupScheme.Dynamic.LeviCocharacterRealizationProof
import Langlands.GroupScheme.EndomorphismFixedSubgroup
import Langlands.GroupScheme.Rational.RootKernelIdentityComparison

/-! # Dominant combinations for successive twisted parabolics -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

namespace NestedTwistedCocharacter

private theorem mapRange {S : Scheme.{u}} {G M N : GroupScheme S} (j : N ⟶ M) (i : M ⟶ G) :
    (SubgroupFunctor.range j).map i = SubgroupFunctor.range (j ≫ i) := by
  rw [← SubgroupFunctor.map_top j, SubgroupFunctor.map_comp, SubgroupFunctor.map_top]

private theorem combination_fixed {S : Scheme.{u}} {G : GroupScheme S}
    {χ τ : (Gm S).toGrp ⟶ G} (hτ : SubgroupFunctor.range τ ≤ Dynamic.centralizer χ)
    (k : ℤ) {σ : G ⟶ G} (hx : χ ≫ σ = χ) (ht : τ ≫ σ = τ) :
    Dynamic.cocharacterCombination χ τ hτ k ≫ σ = Dynamic.cocharacterCombination χ τ hτ k := by
  apply (range_le_endomorphismFixedSubgroup_iff _ _).mp
  intro T x hx'
  obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hx'
  rw [Dynamic.comp_cocharacterCombination]
  exact ((endomorphismFixedSubgroup σ).carrier T).mul_mem
    ((range_le_endomorphismFixedSubgroup_iff _ _).mpr hx T
      (SubgroupFunctor.mem_range.mpr ⟨t ^ k, rfl⟩))
    ((range_le_endomorphismFixedSubgroup_iff _ _).mpr ht T
      (SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩))

variable {F : Type u} [Field F] [TopologicalSpace F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {α : G ≅ G} {β : M ≅ M}

private theorem invariant (L : LeviCoordinates α β)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ M) (hc : IsCentral χ) (hf : χ ≫ β.hom = χ)
    (m : rationalPoints M) :
    (χ ≫ L.levi ≫ L.incl) ≫ (adjointAt α (L.chart.j m)).hom = χ ≫ L.levi ≫ L.incl := by
  have he : χ ≫ (adjointAt β m).hom = χ := by
    rw [adjointAt, Iso.trans_hom, ← Category.assoc, hf, hc.comp_innerIso_hom]
  rw [Category.assoc, ← L.leviSquare m, ← Category.assoc, he]

end NestedTwistedCocharacter

open NestedTwistedCocharacter in
/-- A single dominant combination works at every twisted point of the small Levi. -/
theorem nestedTwistedCocharacter : NestedTwistedCocharacterStatement.{u} := by
  intro F _ _ G M N _ _ _ α β γ' L Q
  let : Smooth G.X.hom := L.reductive.smooth
  let : IsAffineHom G.X.hom := L.reductive.isAffineHom
  obtain ⟨χ, hc, hf, hp⟩ := L.exists_invariantCocharacter
  obtain ⟨τ, ht, he, hq⟩ := Q.exists_invariantCocharacter
  let i := L.levi ≫ L.incl
  let j := Q.levi ≫ Q.incl
  let ξ := χ ≫ i
  let ν := τ ≫ j
  have hi : (Dynamic.centralizer ξ).IsRepresentedBy i := L.leviRepresents χ hp
  have hj : (Dynamic.centralizer ν).IsRepresentedBy j := Q.leviRepresents τ hq
  have hν := Dynamic.range_comp_le_centralizer ξ i hi ν
  obtain ⟨k, hk⟩ := Dynamic.exists_dominant_inclusions ξ (ν ≫ i) hν
  let ψ := Dynamic.cocharacterCombination ξ (ν ≫ i) hν (k : ℤ)
  obtain ⟨hP, hU, hZ⟩ := hk (k : ℤ) le_rfl ψ
    (fun _ t => Dynamic.comp_cocharacterCombination ξ (ν ≫ i) hν (k : ℤ) t)
  obtain ⟨hp', hz', hu'⟩ := Dynamic.realization_cocharacterCombination_of_inclusions
    ξ i hi L.leviClosed ν (k : ℤ) hP hU hZ
  have hr : SubgroupFunctor.range (L.radical ≫ L.incl) = Dynamic.unipotent ξ :=
    Dynamic.range_comp_radical_eq_unipotent_of_reductive L.reductive ξ L.incl hp
      L.radical L.unipotent.1
  have hs : SubgroupFunctor.range (Q.radical ≫ Q.incl) = Dynamic.unipotent ν :=
    Dynamic.range_comp_radical_eq_unipotent_of_reductive Q.reductive ν Q.incl hq
      Q.radical Q.unipotent.1
  refine ⟨ψ, ?_, ⟨(Q.leviClosed.comp L.leviClosed).mono_overHom, ?_⟩, ?_, ?_⟩
  · intro n
    refine combination_fixed hν _ (invariant L χ hc hf (Q.chart.j n)) ?_
    have h : ν ≫ (adjointAt β (Q.chart.j n)).hom = ν := invariant Q τ ht he n
    change (ν ≫ L.levi ≫ L.incl) ≫ _ = ν ≫ L.levi ≫ L.incl
    rw [Category.assoc, ← L.leviSquare, ← Category.assoc, h]
  · change SubgroupFunctor.range (j ≫ i) = Dynamic.centralizer ψ
    exact (mapRange j i).symm.trans ((congrArg (fun H => SubgroupFunctor.map i H) hj.2).trans hz'.symm)
  · change (Dynamic.parabolic ψ).IsPointwiseProduct (SubgroupFunctor.range (Q.incl ≫ i)) _
    rw [← mapRange, hq.2, hr]
    exact hp'.symm ▸ Dynamic.extendFromCentralizer_isPointwiseProduct ξ i hi (Dynamic.parabolic ν)
  · change (Dynamic.unipotent ψ).IsPointwiseProduct
      (SubgroupFunctor.range ((Q.radical ≫ Q.incl) ≫ i)) _
    rw [← mapRange, hs, hr]
    exact hu'.symm ▸ Dynamic.extendFromCentralizer_isPointwiseProduct ξ i hi (Dynamic.unipotent ν)

end Langlands.Stabilization.Local.WeightedPadic
