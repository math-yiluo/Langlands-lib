import Langlands.Endoscopy.LieKernel.RegularGeneric
import Langlands.Endoscopy.Weighted.CommutingUniform
import Langlands.Endoscopy.Weighted.CommutingCoordinates
import Langlands.Endoscopy.Weighted.LieUnitDiscriminant
import Langlands.GroupScheme.Torus.ExistenceProof

/-! # The discriminant in the radical of the commuting nilpotent equations -/

noncomputable section
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Langlands.GroupScheme.Lie.FieldLie
open Module MvPolynomial

namespace Langlands.Endoscopy.LieKernel.OrbitPhase
open Weighted Weighted.RationalLie Weighted.CommutingPerturbation

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 9000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {d n : ℕ}
  (c : FiniteCoordinates G d) (ρ : MatrixRepresentation G (Fin n))

section Rank

variable [LocallyOfFiniteType G.X.hom]

/-- The characteristic polynomial of the adjoint differential in finite coordinates. -/
theorem charpoly_adjoint (z : Space G) :
    ((adjointRepresentation c).kernelDifferential F z).charpoly =
      (LieAlgebra.ad F (Space G) z).charpoly := by
  let e : Space G ≃ₗ[F] (Fin d → F) := c.equiv (.of (CommRingCat.of F) F)
  have h : adjointDifferentialFamily c z = e.conj (LieAlgebra.ad F (Space G) z) := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨y, rfl⟩ := e.surjective w
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact RegularGeneric.adjointDifferentialFamily_coordinates c z y
  rw [← Matrix.charpoly_toLin']
  change (adjointDifferentialFamily c z).charpoly = _
  rw [h]
  exact LinearEquiv.charpoly_conj (R := F) e _

omit [LocallyOfFiniteType G.X.hom] in
/-- Maximal tori over an algebraically closed field have equal Lie dimensions. -/
theorem dimension_eq [IsAlgClosed F] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom S.toGrp.X.hom] [IsAffineHom T.toGrp.X.hom]
    {j : S.toGrp ⟶ G} {i : T.toGrp ⟶ G} (hj : IsMaximalTorus j) (hi : IsMaximalTorus i) :
    Lie.dimension S.toGrp = Lie.dimension T.toGrp := by
  obtain ⟨_, φ, _⟩ := maximalTorusConjugacy F G S T j i hj hi
  let e : S.toGrp ≅ T.toGrp :=
    { hom := CommGroupScheme.groupHom φ.hom
      inv := CommGroupScheme.groupHom φ.inv
      hom_inv_id := congrArg Additive.toMul φ.hom_inv_id
      inv_hom_id := congrArg Additive.toMul φ.inv_hom_id }
  exact Lie.dimension_eq_of_iso e

/-- A nonzero characteristic coefficient at the torus dimension forces every
commuting vector to be semisimple. -/
theorem semisimple_of_coeff [IsAlgClosed F] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i) (y z : Space G)
    (h : ((adjointRepresentation c).kernelDifferential F y).charpoly.coeff
      (Lie.dimension T.toGrp) ≠ 0) (hz : ⁅y,z⁆ = 0) : IsSemisimpleElement G z.toMul := by
  have := Lie.finiteDimensional_lieKernel G
  rw [charpoly_adjoint] at h
  let w := semisimpleKernel G y.toMul
  have hd : finrank F (elementCentralizerLie G w) ≤ Lie.dimension T.toGrp := by
    apply (Submodule.finrank_mono (RegularGeneric.elementCentralizerLie_semisimpleKernel_le y)).trans
    rw [LinearMap.finrank_maxGenEigenspace_zero_eq]
    exact Polynomial.natTrailingDegree_le_of_ne_zero h
  obtain ⟨S, j, hj, hS⟩ := exists_isMaximalTorus_forall_tangent_of_pairwise
    1 G [w] rfl (by simpa [w] using isSemisimpleElement_semisimpleKernel G y.toMul) (by simp)
  obtain ⟨s, hs⟩ := hS w List.mem_cons_self
  have : IsAffineHom S.toGrp.X.hom := hj.2.1.isAffineHom
  have : Mono j.hom.hom := hj.2.1.mono_overHom
  have heq : LinearMap.range (targetMapLinear j F) = elementCentralizerLie G w := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v, rfl⟩
      rw [← hs]
      exact range_le_elementCentralizer_target j s _
        (SubgroupFunctor.mem_range.mpr ⟨v.toMul.val, rfl⟩)
    · rw [LinearMap.finrank_range_of_inj (targetMapLinear_injective j F)]
      exact hd.trans (dimension_eq hj hi).symm.le
  have hc := mem_elementCentralizerLie_of_lie_eq_zero G y z hz
  obtain ⟨v, hv⟩ := heq.ge (elementCentralizerLie_le_semisimpleKernel c y.toMul hc)
  rw [← show targetMap j F v.toMul = z.toMul from congrArg Additive.toMul hv]
  exact (isSemisimpleElement_of_isSplitTorus
    (hj.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting) v.toMul).map j

variable {K : Type u} [Field K] [Algebra F K] [IsAlgClosed K]
local notation "b" => algebraBaseMap F K
local notation "H" => Functor.obj (GroupScheme.baseChange b) G

private local instance : IsAffineHom (H).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom b))
private local instance : LocallyOfFiniteType (H).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom b))
private local instance [Smooth G.X.hom] : Smooth (H).X.hom :=
  inferInstanceAs (Smooth (Limits.pullback.snd G.X.hom b))

variable [Smooth G.X.hom] [ConnectedSpace G.X.left]

/-- All tangent vectors with toral centralizer have the same kernel dimension. -/
theorem rank_eq {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i)
    {x : Space G} (hx : ToralCentralizer G x.toMul) :
    finrank F (LinearMap.ker (LieAlgebra.ad F (Space G) x)) = Lie.dimension T.toGrp := by
  obtain ⟨S, j, hj, hr⟩ := hx
  have : IsAffineHom S.toGrp.X.hom := hj.2.1.isAffineHom
  have : Mono j.hom.hom := hj.2.1.mono_overHom
  rw [← RegularGeneric.elementCentralizerLie_eq_ker, elementCentralizerLie,
    SubgroupFunctor.lie_eq_range _ F j hr, LinearMap.finrank_range_of_inj
      (targetMapLinear_injective j F)]
  let K := AlgebraicClosure F
  let a := algebraBaseMap F K
  let D := (GroupScheme.baseChange a).obj G
  have : ConnectedSpace D.X.left := G.connectedSpace_baseChange_of_smooth_affine a
  have := hi.1.smooth
  have := hj.1.smooth
  have : LocallyOfFiniteType T.toGrp.X.hom := inferInstance
  have : LocallyOfFiniteType S.toGrp.X.hom := inferInstance
  have := TorusExistence.isAffineHom_baseChange K T.toGrp
  have := TorusExistence.isAffineHom_baseChange K S.toGrp
  unfold Lie.dimension
  rw [← TorusExistence.finrank_lieKernel_baseChange S.toGrp K,
      ← TorusExistence.finrank_lieKernel_baseChange T.toGrp K]
  exact dimension_eq (G := D) ((maximalTorusBaseChange F K G S j hj.1 hj.2.1).mp hj)
    ((maximalTorusBaseChange F K G T i hi.1 hi.2.1).mp hi)

/-- In finite coordinates over an algebraically closed extension, a nonzero
nilpotent vector commuting with `y` forces its rank coefficient to vanish. -/
theorem coeff_eq_zero {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i)
    (hρ : Function.Injective (ρ.kernelDifferential K))
    (y z : Additive (lieKernel G K)) (hz : z ≠ 0) (hc : ⁅y,z⁆ = 0)
    (hp : (ρ.kernelDifferential K z).charpoly = (ρ.kernelDifferential K 0).charpoly) :
    ((adjointRepresentation c).kernelDifferential K y).charpoly.coeff
      (Lie.dimension T.toGrp) = 0 := by
  have : ConnectedSpace (H).X.left := G.connectedSpace_baseChange_of_smooth_affine b
  have := hi.1.smooth
  have : LocallyOfFiniteType T.toGrp.X.hom := inferInstance
  have := TorusExistence.isAffineHom_baseChange K T.toGrp
  let e := kernelBaseChangeLinearEquiv F K G K
  have he (u : Additive (lieKernel G K)) :
      kernelBaseChangeEquiv F K G K (e.symm u).toMul = u.toMul :=
    congrArg Additive.toMul (e.apply_symm_apply u)
  by_contra h
  have hs : IsSemisimpleElement (H) (e.symm z).toMul := by
    apply semisimple_of_coeff (c.baseChange F K)
      ((maximalTorusBaseChange F K G T i hi.1 hi.2.1).mp hi) (e.symm y)
    · change ((adjointRepresentation (c.baseChange F K)).tangentMatrix K (e.symm y).toMul).charpoly.coeff
        (finrank K (Additive (lieKernel ((GroupScheme.baseChange b).obj T.toGrp) K))) ≠ 0
      rw [adjointRepresentation_baseChange_tangentMatrix, he,
        TorusExistence.finrank_lieKernel_baseChange T.toGrp K]
      exact h
    · apply e.injective
      rw [map_zero, show e ⁅e.symm y,e.symm z⁆ = ⁅e (e.symm y),e (e.symm z)⁆ from
        kernelBaseChangeLinearEquiv_lie F K G _ _, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, hc]
  have hn : IsNilpotent (ρ.kernelDifferential K z) := by
    have ha := Matrix.aeval_self_charpoly (ρ.kernelDifferential K z)
    rw [hp, map_zero, Matrix.charpoly_zero, map_pow, Polynomial.aeval_X] at ha
    exact ⟨_, ha⟩
  have hss := hs n (ρ.baseChange b)
  rw [ρ.tangentMatrix_baseChange, he] at hss
  exact hz (hρ ((hss.eq_zero_of_isNilpotent hn).trans (map_zero _).symm))

end Rank

section Equations

local notation "R" => MvPolynomial (Fin 4 × Fin d) F

/-- The rank coefficient in the first block. -/
def rankPolynomial (r : ℕ) : R :=
  ((adjointRepresentation c).kernelDifferential R (blockVector c X 0)).charpoly.coeff r

/-- The first two blocks commute, some coordinate of the second is one, its
characteristic polynomial in `ρ` agrees with that of the last block, and that
last block is zero. The third block of `pairPolynomials` is unused. -/
def equations : Set R :=
  {pairPolynomials c ρ 0 none} ∪
    Set.range (fun j : Fin d => pairPolynomials c ρ 0 (some (.inl j))) ∪
    Set.range (fun j : ℕ => pairPolynomials c ρ 0 (some (.inr (.inr j)))) ∪
    Set.range (fun j : Fin d => X (3,j))

theorem rankPolynomial_eval {A : Type u} [CommRing A] [Algebra F A] (r : ℕ)
    (t : Fin 4 × Fin d → A) :
    aeval t (rankPolynomial c r) =
      ((adjointRepresentation c).kernelDifferential A (blockVector c t 0)).charpoly.coeff r := by
  unfold rankPolynomial
  rw [tangent_charpoly_coeff_map, blockVector_eval]

/-- The power of the discriminant in the commuting nilpotent ideal is
independent of the elements on which the equations are evaluated. -/
theorem exists_power_mem [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i)
    (hρ : Function.Injective (ρ.kernelDifferential (AlgebraicClosure F))) :
    ∃ m : ℕ, rankPolynomial c (Lie.dimension T.toGrp) ^ m ∈ Ideal.span (equations c ρ) := by
  let K := AlgebraicClosure F
  change rankPolynomial c (Lie.dimension T.toGrp) ∈ (Ideal.span (equations c ρ)).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), zeroLocus_span]
  intro t ht
  have h : ∀ p ∈ equations c ρ, aeval t p = 0 := ht
  have hw : blockVector c t 3 = 0 := by
    apply (c.equiv (.of (CommRingCat.of F) K)).injective
    rw [map_zero]
    funext j
    exact (blockVector_coord c t 3 j).trans
      ((aeval_X t (3,j)).symm.trans (h _ (Or.inr (Set.mem_range_self j))))
  rw [rankPolynomial_eval]
  apply coeff_eq_zero c ρ hi hρ _ (blockVector c t 1)
  · have he := h _ (Or.inl (Or.inl (Or.inl (Set.mem_singleton _))))
    rw [pairPolynomials_eval] at he
    intro hzero
    simp [pairEquations, hzero] at he
  · apply (c.equiv (.of (CommRingCat.of F) K)).injective
    rw [map_zero]
    funext j
    have he := h _ (Or.inl (Or.inl (Or.inr (Set.mem_range_self j))))
    rw [pairPolynomials_eval] at he
    exact he
  · apply Polynomial.ext
    intro j
    have he := h _ (Or.inl (Or.inr (Set.mem_range_self j)))
    rw [pairPolynomials_eval, hw] at he
    exact sub_eq_zero.mp he

end Equations

end Langlands.Endoscopy.LieKernel.OrbitPhase
