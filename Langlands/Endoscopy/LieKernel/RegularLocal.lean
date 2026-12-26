import Langlands.Endoscopy.LieKernel.RegularCartanConull
import Langlands.Endoscopy.Weighted.OrdinaryShift
import Langlands.Endoscopy.Weighted.LeviDescentActualProof
import Langlands.Endoscopy.Weighted.UnitSpecializationProof
import Langlands.Endoscopy.Weighted.AdjointSliceNeighbourhoodProof

/-! # Points near a regular point are conjugate into its Lie centralizer -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.RegularLocal

open _root_.CategoryTheory _root_.AlgebraicGeometry Filter _root_.Topology MulAction
open Langlands.GroupScheme Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances

universe u v

set_option backward.isDefEq.respectTransparency false

section Linear

variable {F : Type u} [Field F] {L : Type v} [LieRing L] [LieAlgebra F L]

/-- When the kernel of `ad v` is `C`, the Lie discriminant of `v` is the determinant of `ad v`
modulo `C`. -/
theorem lieDiscriminant_eq_det (C : Submodule F L) (v : L)
    (hC : LinearMap.ker (LieAlgebra.ad F L v) = C) (h : C ≤ C.comap (LieAlgebra.ad F L v)) :
    lieDiscriminant F v = LinearMap.det (C.mapQ C (LieAlgebra.ad F L v) h) := by
  have key : ∀ (P Q : Submodule F L) (_ : P = Q) (h₁ : P ≤ P.comap (LieAlgebra.ad F L v))
      (h₂ : Q ≤ Q.comap (LieAlgebra.ad F L v)),
      LinearMap.det (P.mapQ P (LieAlgebra.ad F L v) h₁) =
        LinearMap.det (Q.mapQ Q (LieAlgebra.ad F L v) h₂) := by
    rintro P _ rfl h₁ h₂
    rfl
  exact key _ _ hC _ _

/-- When the kernel of `ad v` is `C` and the Lie discriminant of `v` is nonzero, `C` and the
range of `ad v` span the whole space. -/
theorem sup_range_eq_top [FiniteDimensional F L] (C : Submodule F L) (v : L)
    (hC : LinearMap.ker (LieAlgebra.ad F L v) = C) (h : C ≤ C.comap (LieAlgebra.ad F L v))
    (hv : lieDiscriminant F v ≠ 0) : C ⊔ LinearMap.range (LieAlgebra.ad F L v) = ⊤ := by
  have hd : IsUnit (LinearMap.det (C.mapQ C (LieAlgebra.ad F L v) h)) := by
    rw [← lieDiscriminant_eq_det C v hC h]
    exact isUnit_iff_ne_zero.mpr hv
  have hsurj := ((Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr hd)).2
  rw [eq_top_iff]
  intro z _
  obtain ⟨q, hq⟩ := hsurj (Submodule.Quotient.mk z)
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective C q
  rw [Submodule.mapQ_apply, Submodule.Quotient.eq] at hq
  have hz : z = -(LieAlgebra.ad F L v w - z) + LieAlgebra.ad F L v w := by
    abel
  rw [hz]
  exact Submodule.add_mem_sup (C.neg_mem hq) (LinearMap.mem_range_self _ w)

variable [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace L] [IsModuleTopology F L]
  [FiniteDimensional F L]

/-- The determinant of `ad v` modulo a fixed subspace `C` is the restriction of a continuous
function, wherever `ad v` preserves `C`. -/
theorem exists_continuous_det (C : Submodule F L) :
    ∃ Δ : L → F, Continuous Δ ∧ ∀ v (h : C ≤ C.comap (LieAlgebra.ad F L v)),
      Δ v = LinearMap.det (C.mapQ C (LieAlgebra.ad F L v) h) := by
  classical
  have : ContinuousSMul F L := IsModuleTopology.toContinuousSMul F L
  have : IsTopologicalAddGroup L := IsModuleTopology.isTopologicalAddGroup F L
  let b := Module.finBasis F (L ⧸ C)
  let u : Fin (Module.finrank F (L ⧸ C)) → L := fun j =>
    (Submodule.Quotient.mk_surjective C (b j)).choose
  have hu (j) : Submodule.Quotient.mk (u j) = b j :=
    (Submodule.Quotient.mk_surjective C (b j)).choose_spec
  let A : L → Matrix (Fin (Module.finrank F (L ⧸ C))) (Fin (Module.finrank F (L ⧸ C))) F :=
    fun v => Matrix.of fun i j => b.repr (C.mkQ ⁅v, u j⁆) i
  refine ⟨fun v => (A v).det, ?_, fun v h => ?_⟩
  · apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    let ℓ : L →ₗ[F] F :=
      { toFun := fun v => b.repr (C.mkQ ⁅v, u j⁆) i
        map_add' := by
          intro a c
          simp only [add_lie, map_add, Finsupp.add_apply]
        map_smul' := by
          intro c a
          simp only [smul_lie, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply] }
    exact IsModuleTopology.continuous_of_linearMap ℓ
  · change (A v).det = _
    rw [← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, ← hu j, Submodule.mapQ_apply]
    rfl

variable [T2Space F]

/-- Every subspace of a subspace of a finite-dimensional space with its module topology is
closed in the subspace topology. -/
theorem isClosed_submodule (V : Submodule F L) (W : Submodule F V) : IsClosed (W : Set V) := by
  obtain ⟨c⟩ := RegularNull.nonempty_coordinates V
  have hφ (φ : Module.Dual F V) : Continuous φ := by
    have hc : Continuous (φ ∘ₗ (c.symm : (Fin (Module.finrank F V) → F) →ₗ[F] V)) :=
      IsModuleTopology.continuous_of_linearMap _
    have he : (φ : V → F) = (φ ∘ₗ (c.symm : (Fin (Module.finrank F V) → F) →ₗ[F] V)) ∘ c := by
      funext w
      simp
    rw [he]
    exact hc.comp c.continuous
  have hW : (W : Set V) = ⋂ φ ∈ W.dualAnnihilator, {w | φ w = 0} := by
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W w).symm
  rw [hW]
  exact isClosed_biInter fun φ _ => isClosed_eq (hφ φ) continuous_const

end Linear

section Conjugation

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Rational conjugation preserves regularity. -/
theorem regular_smul (g : rationalPoints G) {v : Space G} (hv : Regular G v) :
    Regular G (g • v) := by
  obtain ⟨hd, S, t, ht, hZ⟩ := hv
  refine ⟨?_, S, t ≫ (G.innerIso g⁻¹).inv, ht.comp_iso (G.innerIso g⁻¹).symm, ?_⟩
  · rw [LeviDescentActual.lieDiscriminant_smul_rational]
    exact hd
  · apply GeometricLie.centralizer_shift g⁻¹
    rw [inv_smul_smul]
    exact hZ

omit [LocallyOfFiniteType G.X.hom] in
/-- Rational conjugation by `g` carries the torus of `v` onto the torus of `g • v`. -/
theorem sendsTorus_smul (g : rationalPoints G) {x v : Space G} (h : torus G v = torus G x) :
    SendsTorus G x (g • v) g := by
  intro s
  rw [← h, mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul,
    smul_left_cancel_iff]

omit [LocallyOfFiniteType G.X.hom] in
/-- Centralizers of a point are closed under the bracket. -/
theorem lie_mem_cartan {x v w : Space G} (hv : v ∈ Cartan G x) (hw : w ∈ Cartan G x) :
    ⁅v, w⁆ ∈ Cartan G x := by
  rw [Cartan, LinearMap.mem_ker, LieModule.toEnd_apply_apply] at hv hw ⊢
  rw [leibniz_lie, hv, hw, zero_lie, lie_zero, add_zero]

omit [LocallyOfFiniteType G.X.hom] in
/-- Every point lies in its own Lie centralizer. -/
theorem mem_cartan_self (x : Space G) : x ∈ Cartan G x := by
  rw [Cartan, LinearMap.mem_ker, LieModule.toEnd_apply_apply, lie_self]

omit [LocallyOfFiniteType G.X.hom] in
/-- The Lie centralizer of `x` is the kernel of `ad x`. -/
theorem ker_ad_eq_cartan (x : Space G) :
    LinearMap.ker (LieAlgebra.ad F (Space G) x) = Cartan G x := by
  ext w
  rw [LinearMap.mem_ker, Cartan, LinearMap.mem_ker, LieAlgebra.ad_apply,
    LieModule.toEnd_apply_apply]

omit [LocallyOfFiniteType G.X.hom] in
/-- The Lie centralizer of `x` is stable under `ad v` for every `v` in it. -/
theorem cartan_le_comap {x v : Space G} (hv : v ∈ Cartan G x) :
    Cartan G x ≤ (Cartan G x).comap (LieAlgebra.ad F (Space G) v) := by
  intro w hw
  rw [Submodule.mem_comap, LieAlgebra.ad_apply]
  exact lie_mem_cartan hv hw

end Conjugation

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [CharZero F] in
/-- Near a point with nonzero Lie discriminant, every point is a rational conjugate of a point
of its Lie centralizer lying in any prescribed neighbourhood. -/
theorem eventually_conj_cartan (hG : IsConnectedReductive G) (x : Space G)
    (hx : lieDiscriminant F x ≠ 0) (U : Set (Space G)) (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ g : rationalPoints G, ∃ v ∈ Cartan G x, v ∈ U ∧ g • v = y := by
  have : FiniteDimensional F (Space G) := Lie.finiteDimensional_lieKernel G
  have : Smooth G.X.hom := hG.smooth
  have hsup : Cartan G x ⊔ LinearMap.range (LieAlgebra.ad F (Space G) x) = ⊤ :=
    sup_range_eq_top (Cartan G x) x (ker_ad_eq_cartan x) (cartan_le_comap (mem_cartan_self x)) hx
  exact RationalLie.adjointSlice G x (Cartan G x) (mem_cartan_self x) hsup U hU

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Near a regular point, every point of its Lie centralizer is regular, has the same rational
torus and has the same discriminant factor. -/
theorem exists_good_nhds (hG : IsConnectedReductive G) (x : Space G) (hx : Regular G x) :
    ∃ M ∈ 𝓝 x, ∀ v ∈ Cartan G x, v ∈ M →
      Regular G v ∧ torus G v = torus G x ∧
        lieDiscriminantFactor F v = lieDiscriminantFactor F x := by
  classical
  have : FiniteDimensional F (Space G) := Lie.finiteDimensional_lieKernel G
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have : T2Space F := LocalFieldTopology.t2Space F
  have hxx : x ∈ Cartan G x := mem_cartan_self x
  have hinv (v : Space G) (hv : v ∈ Cartan G x) :
      Cartan G x ≤ (Cartan G x).comap (LieAlgebra.ad F (Space G) v) :=
    cartan_le_comap hv
  obtain ⟨s, hs, hW, hgood⟩ := RegularCartan.exists_bad hG x hx
  have hB : IsClosed (⋃ W ∈ s, (W : Set (Cartan G x))) :=
    hs.isClosed_biUnion fun W _ => isClosed_submodule (Cartan G x) W
  obtain ⟨Z, hZ, hZB⟩ := isClosed_induced_iff.mp hB
  have hxZ : x ∉ Z := by
    intro h
    have hmem : (⟨x, hxx⟩ : Cartan G x) ∈ ⋃ W ∈ s, (W : Set (Cartan G x)) := by
      rw [← hZB]
      exact h
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hmem
    obtain ⟨W, hWs, hxW⟩ := hmem
    exact hW W hWs _ hxW rfl
  obtain ⟨Δ, hΔc, hΔ⟩ := exists_continuous_det (Cartan G x)
  have hΔx : Δ x = lieDiscriminant F x := by
    rw [hΔ x (hinv x hxx),
      lieDiscriminant_eq_det (Cartan G x) x (ker_ad_eq_cartan x) (hinv x hxx)]
  have hx0 : Δ x ≠ 0 := by
    rw [hΔx]
    exact hx.1
  have hev := hΔc.continuousAt.eventually
    (Unramified.residueNormalizedAbsoluteValue_eventually_eq hx0)
  refine ⟨Zᶜ ∩ {v | LocalField.residueNormalizedAbsoluteValue F (Δ v) =
      LocalField.residueNormalizedAbsoluteValue F (Δ x)},
    inter_mem (hZ.isOpen_compl.mem_nhds hxZ) hev, fun v hvC hvM => ?_⟩
  have hvW : ∀ W ∈ s, (⟨v, hvC⟩ : Cartan G x) ∉ W := by
    intro W hWs hvW
    apply hvM.1
    have hmem : (⟨v, hvC⟩ : Cartan G x) ∈ Subtype.val ⁻¹' Z := by
      rw [hZB]
      exact Set.mem_biUnion hWs hvW
    exact hmem
  obtain ⟨hreg, htor, hcart⟩ := hgood ⟨v, hvC⟩ hvW
  refine ⟨hreg, htor, ?_⟩
  have hv' : lieDiscriminant F v = Δ v := by
    rw [hΔ v (hinv v hvC), lieDiscriminant_eq_det (Cartan G x) v
      ((ker_ad_eq_cartan v).trans hcart) (hinv v hvC)]
  rw [lieDiscriminantFactor, lieDiscriminantFactor, hv', ← hΔx, hvM.2]

/-- Near a regular point `x` every point `y` is regular, has the same discriminant factor as
`x`, and admits a rational point `g` whose conjugation carries the rational torus of `x` onto
that of `y` (`SendsTorus G x y g`). The point `y` itself need not be conjugate to `x`: it is
`g • v` for a varying regular `v` in the Lie centralizer of `x`. -/
theorem eventually_regular (hG : IsConnectedReductive G) (x : Space G) (hx : Regular G x) :
    ∀ᶠ y in 𝓝 x, Regular G y ∧ lieDiscriminantFactor F y = lieDiscriminantFactor F x ∧
      ∃ g, SendsTorus G x y g := by
  obtain ⟨M, hM, hgood⟩ := exists_good_nhds hG x hx
  filter_upwards [eventually_conj_cartan hG x hx.1 M hM] with y hy
  obtain ⟨g, v, hvC, hvM, rfl⟩ := hy
  obtain ⟨hreg, htor, hfac⟩ := hgood v hvC hvM
  refine ⟨regular_smul g hreg, ?_, g, sendsTorus_smul g htor⟩
  rw [lieDiscriminantFactor, LeviDescentActual.lieDiscriminant_smul_rational, ← hfac]
  rfl

/-- The regular points form an open set. -/
theorem isOpen_regular (hG : IsConnectedReductive G) : IsOpen {x : Space G | Regular G x} :=
  isOpen_iff_mem_nhds.mpr fun x hx => (eventually_regular hG x hx).mono fun _ hy => hy.1

end Local

end Langlands.Endoscopy.LieKernel.RegularLocal
