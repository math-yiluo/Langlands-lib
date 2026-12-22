import Langlands.Endoscopy.Weighted.CommutingEquations

/-! # A uniform bound for normalized commuting pairs -/

noncomputable section
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped Langlands.GroupScheme.Lie.FieldLie
open MvPolynomial ValuativeRel

namespace Langlands.Endoscopy.Weighted.CommutingPerturbation

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 10000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {d n : ℕ}
  (c : FiniteCoordinates G d) (ρ : MatrixRepresentation G (Fin n))
  (x : Additive (lieKernel G F))

section Geometric

variable [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]
  {K : Type u} [Field K] [Algebra F K] [IsAlgClosed K]

local notation "b" => algebraBaseMap F K
local notation "H" => Functor.obj (GroupScheme.baseChange b) G

private local instance : IsAffineHom (H).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom b))
private local instance : LocallyOfFiniteType (H).X.hom :=
  inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom b))
private local instance : Smooth (H).X.hom :=
  inferInstanceAs (Smooth (Limits.pullback.snd G.X.hom b))

/-- The equations with both errors zero have no solution over an
algebraically closed extension. -/
theorem pairEquations_no_zero (hx : ToralCentralizer G x.toMul)
    (hi : Function.Injective (ρ.kernelDifferential K)) (y z : Additive (lieKernel G K))
    (h : ∀ i, pairEquations c ρ x y z 0 0 i = 0) : False := by
  obtain ⟨⟨i, hi'⟩, hcomm, hy, hz⟩ := (pairEquations_zero_iff c ρ x y z 0 0).mp h
  rw [add_zero] at hy
  have : ConnectedSpace (H).X.left := G.connectedSpace_baseChange_of_smooth_affine b
  let e := kernelBaseChangeLinearEquiv F K G K
  have hc : e.symm z ∈ elementCentralizerLie (H) (e.symm y).toMul := by
    refine mem_elementCentralizerLie_of_lie_eq_zero (H) (e.symm y) (e.symm z) ?_
    apply e.injective
    rw [map_zero, show e ⁅e.symm y,e.symm z⁆ = ⁅e (e.symm y),e (e.symm z)⁆ from
      kernelBaseChangeLinearEquiv_lie F K G _ _, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, hcomm]
  have he (u : Additive (lieKernel G K)) :
      kernelBaseChangeEquiv F K G K (e.symm u).toMul = u.toMul :=
    congrArg Additive.toMul (e.apply_symm_apply u)
  have hs := commuting_semisimple (c.baseChange F K) (hx.baseChange K) (y := (e.symm y).toMul)
    (z := (e.symm z).toMul) (by
      rw [adjointRepresentation_baseChange_tangentMatrix,
        adjointRepresentation_baseChange_tangentMatrix, he,
        show kernelBaseChangeEquiv F K G K (kernelFieldExtension G x.toMul) =
          lieKernelMap G (Algebra.ofId F K) x.toMul from
          (kernelBaseChangeEquiv F K G K).apply_symm_apply _]
      exact hy) hc
  have hn : IsNilpotent (ρ.kernelDifferential K z) := by
    have ha := Matrix.aeval_self_charpoly (ρ.kernelDifferential K z)
    rw [hz, map_zero, Matrix.charpoly_zero, map_pow, Polynomial.aeval_X] at ha
    exact ⟨_, ha⟩
  have hρ := hs n (ρ.baseChange b)
  rw [ρ.tangentMatrix_baseChange, he] at hρ
  have hz' : z = 0 := hi ((hρ.eq_zero_of_isNilpotent hn).trans (map_zero _).symm)
  rw [hz', (c.equiv (.of (CommRingCat.of F) K)).map_zero] at hi'
  exact zero_ne_one hi'

end Geometric

/-- The pair equations together with all variables in the two error blocks. -/
def pairSystem : Set (MvPolynomial (Fin 4 × Fin d) F) :=
  Set.range (pairPolynomials c ρ x) ∪
    (Set.range (fun i : Fin d => X (2, i)) ∪ Set.range (fun i : Fin d => X (3, i)))

theorem pairSystem_no_zero [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    (hx : ToralCentralizer G x.toMul) (hi : Function.Injective (ρ.kernelDifferential (AlgebraicClosure F)))
    (t : Fin 4 × Fin d → AlgebraicClosure F) (h : ∀ p ∈ pairSystem c ρ x, aeval t p = 0) :
    False := by
  have hzero (j : Fin 4) (hj : j = 2 ∨ j = 3) : blockVector c t j = 0 := by
    let e := c.equiv (.of (CommRingCat.of F) (AlgebraicClosure F))
    apply e.injective
    rw [e.map_zero]
    funext i
    have hh : X (j,i) ∈ pairSystem c ρ x := by
      rcases hj with rfl | rfl
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
    exact (blockVector_coord c t j i).trans ((aeval_X t (j,i)).symm.trans (h _ hh))
  apply pairEquations_no_zero c ρ x hx hi (blockVector c t 0) (blockVector c t 1)
  intro j
  have hj := h _ (Or.inl (Set.mem_range_self j))
  rw [pairPolynomials_eval, hzero 2 (.inl rfl), hzero 3 (.inr rfl)] at hj
  exact hj

variable {K : Type u} [Field K] [Algebra F K] [ValuativeRel K]

local notation "e" => c.equiv (CommAlgCat.of (CommRingCat.of F) K)

/-- Exclusion at a given radius of a normalized commuting pair with
the two specified characteristic polynomials. -/
def ExcludesPair (a : K) : Prop :=
  ∀ y z v w : Additive (lieKernel G K),
    (∀ i, e y i ≤ᵥ 1) → (∀ i, e z i ≤ᵥ 1) →
    (∀ i, e v i <ᵥ a) → (∀ i, e w i <ᵥ a) →
    (∃ i, e z i = 1) → ⁅y,z⁆ = 0 →
    ((adjointRepresentation c).kernelDifferential K y).charpoly =
      ((adjointRepresentation c).kernelDifferential K
        (lieKernelMapLinear G (Algebra.ofId F K) x + v)).charpoly →
    (ρ.kernelDifferential K z).charpoly = (ρ.kernelDifferential K w).charpoly → False

private theorem excludesPair_of_system (a : K) (ha : 0 <ᵥ a) (ha' : a ≤ᵥ 1)
    (h : ∀ t : Fin 4 × Fin d → K, (∀ j, t j ≤ᵥ 1) →
      (∀ p ∈ pairSystem c ρ x, aeval t p <ᵥ a) → False) :
    ExcludesPair c ρ x a := by
  intro y z v w hy hz hv hw hn hc h₁ h₂
  let u : Fin 4 → Additive (lieKernel G K) := ![y,z,v,w]
  let t : Fin 4 × Fin d → K := fun j => e (u j.1) j.2
  have ht (j : Fin 4) : blockVector c t j = u j := (e).symm_apply_apply (u j)
  apply h t
  · rintro ⟨j,i⟩
    fin_cases j
    · exact hy i
    · exact hz i
    · exact vle_trans (hv i).vle ha'
    · exact vle_trans (hw i).vle ha'
  · rintro p (⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩)
    · rw [pairPolynomials_eval, ht, ht, ht, ht]
      have hj := (pairEquations_zero_iff c ρ x y z v w).mpr ⟨hn,hc,h₁,h₂⟩ j
      exact hj.symm ▸ ha
    · rw [aeval_X]
      exact hv i
    · rw [aeval_X]
      exact hw i

/-- One nonzero radius from the ground field suffices in all valued
extensions. The auxiliary representation need only have injective
differential over the algebraic closure. -/
theorem uniform_excludesPair [ValuativeRel F] [LocallyOfFiniteType G.X.hom]
    [Smooth G.X.hom] [ConnectedSpace G.X.left]
    (hx : ToralCentralizer G x.toMul)
    (hi : Function.Injective (ρ.kernelDifferential (AlgebraicClosure F))) :
    ∃ a : F, a ≠ 0 ∧ a ≤ᵥ 1 ∧
      ∀ (L : Type u) [Field L] [Algebra F L] [ValuativeRel L] [ValuativeExtension F L],
        ExcludesPair c ρ x (algebraMap F L a) := by
  obtain ⟨a, ha, ha', h⟩ := uniform_nullstellensatz (pairSystem c ρ x)
    (pairSystem_no_zero c ρ x hx hi)
  refine ⟨a, ha, ha', ?_⟩
  intro L _ _ _ _
  apply excludesPair_of_system c ρ x _ (zero_vlt_iff.mpr ((map_ne_zero _).mpr ha)) _ (h L)
  simpa only [map_one] using (ValuativeExtension.vle_iff_vle (B := L) _ _).mpr ha'

end Langlands.Endoscopy.Weighted.CommutingPerturbation
