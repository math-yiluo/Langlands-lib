import Langlands.Endoscopy.Weighted.OpenLieSlice
import Langlands.Endoscopy.Weighted.SeparableSlice
import Langlands.Endoscopy.Weighted.ToralOrbitClosed
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Closed rational adjoint orbits of semisimple Lie elements -/

noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial Filter Topology
open scoped ValuativeRel CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme MulAction
open scoped GroupScheme.Lie.FieldLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 10000

attribute [local instance] actualDescentLieTop actualDescentLieContinuousAdd

section Complete

variable {F : Type u} [NontriviallyNormedField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The linear slice consisting of vectors commuting with `y`. -/
def commutingVectors (y : Space G) : Submodule F (Space G) :=
  LinearMap.ker (LieAlgebra.ad F (Space G) y)

theorem open_commutingVectors [CompleteSpace F] [Smooth G.X.hom] (y : Space G)
    (hd : Disjoint (commutingVectors y) (LinearMap.range (LieAlgebra.ad F (Space G) y)))
    (W : Set (Space G)) (hW : IsOpen W) (hy : y ∈ W) :
    ∃ U : Set (Space G), IsOpen U ∧ y ∈ U ∧ ∀ v ∈ U,
      ∃ (g : rationalPoints G) (z : Space G), z ∈ W ∧ ⁅y, z⁆ = 0 ∧ g • z = v := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  let c := Lie.finiteCoordinates G
  let e := Lie.coordinateEquiv c F
  let H := commutingVectors y
  let b := (Module.finBasis F H).equivFun
  let L := H.subtype.comp b.symm.toLinearMap
  let B := LinearMap.toMatrix' (e.toLinearMap.comp L)
  have hB (t) : B *ᵥ t = e (L t) := LinearMap.toMatrix'_mulVec _ t
  have hmem : y ∈ H := LinearMap.mem_ker.mpr (lie_self y)
  let t₀ := b ⟨y, hmem⟩
  have hL (z : H) : L (b z) = z := by
    change (b.symm (b z) : H).val = _
    rw [b.symm_apply_apply]
  have h₀ : L t₀ = y := hL ⟨y, hmem⟩
  have hs := Lie.range_sup_eq_top_of_ker_le (LieAlgebra.ad F (Space G) y) H le_rfl hd
  have htan : ∀ v, ∃ (ξ : lieKernel G F) (t : Fin (Module.finrank F H) → F),
      (Lie.adjointRepresentation c).tangentMatrix F ξ *ᵥ (B *ᵥ t₀) + B *ᵥ t = v := by
    intro v
    have hx : e.symm v ∈ LinearMap.range (LieAlgebra.ad F (Space G) y) ⊔ H := by
      rw [hs]
      exact Submodule.mem_top
    obtain ⟨_, ⟨w, rfl⟩, z, hz, hwz⟩ := Submodule.mem_sup.mp hx
    change ⁅y, w⁆ + z = _ at hwz
    refine ⟨(-w).toMul, b ⟨z, hz⟩, ?_⟩
    rw [hB, h₀, hB, hL]
    have hbr := Lie.adjointKernelDifferential_mulVec c F (-w) y
    rw [MatrixRepresentation.kernelDifferential_apply, neg_lie, lie_skew] at hbr
    change _ + e z = _
    change (Lie.adjointRepresentation c).tangentMatrix F (-w).toMul *ᵥ e y =
      e ⁅y, w⁆ at hbr
    rw [hbr, ← map_add, hwz, e.apply_symm_apply]
  obtain ⟨V, ho, hm, hv⟩ := OpenLieSlice.exists_open_slice (Lie.adjointRepresentation c)
    B t₀ htan (L ⁻¹' W) (hW.preimage (IsModuleTopology.continuous_of_linearMap L))
      (show L t₀ ∈ W by rwa [h₀])
  rw [hB, h₀] at hm
  refine ⟨e ⁻¹' V, ho.preimage (IsModuleTopology.continuous_of_linearMap e.toLinearMap),
    hm, fun v h => ?_⟩
  obtain ⟨g, t, ht, hg⟩ := hv (e v) h
  refine ⟨(AffineWeil.sectionsCoeffEquiv F G).symm g, L t, ht,
    LinearMap.mem_ker.mp (b.symm t).property, e.injective ?_⟩
  rw [hB] at hg
  change e (adjoint G F (AffineWeil.sectionsCoeffEquiv F G
    ((AffineWeil.sectionsCoeffEquiv F G).symm g)) (L t)) = e v
  rw [MulEquiv.apply_symm_apply]
  exact (Lie.adjointRepresentation_affineAction c (.of (CommRingCat.of F) F) g (L t)).symm.trans hg

variable {n : ℕ} (ρ : MatrixRepresentation G (Fin n))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem aeval_smul_eq_zero (x : Space G) (p : F[X])
    (hx : aeval (ρ.kernelDifferential F x) p = 0) (g : rationalPoints G) :
    aeval (ρ.kernelDifferential F (g • x)) p = 0 := by
  let a := ρ.kernelDifferential F (g • x)
  let b := ρ.kernelDifferential F x
  let k := AffineWeil.sectionsCoeffEquiv F G g
  let m : GL (Fin n) F := ρ.affineMatrix (.of (CommRingCat.of F) F) k
  let M : Matrix (Fin n) (Fin n) F := m
  have he : a = M * b * (↑m⁻¹ : Matrix (Fin n) (Fin n) F) :=
    ρ.tangentMatrix_conjugation F k x.toMul
  have hz : a * M - M * b = 0 := by
    rw [he, mul_assoc]
    change M * b * ((↑m⁻¹ : Matrix (Fin n) (Fin n) F) * (m : Matrix (Fin n) (Fin n) F)) - M * b = 0
    rw [Units.inv_mul, mul_one, sub_self]
  obtain ⟨_, _, _, h⟩ := SeparableSlice.difference a p
  have hh := h b M (by rw [hz]; exact Commute.zero_right b)
  change aeval b p = 0 at hx
  rw [hz, mul_zero, hx, mul_zero, sub_zero] at hh
  exact m.isUnit.mul_right_cancel (hh.symm.trans (zero_mul M).symm)

theorem closed_orbit_of_separable [CompleteSpace F] [Smooth G.X.hom]
    (hi : Function.Injective (ρ.kernelDifferential F))
    (x : Space G) {p : F[X]} (hp : p.Separable) (hx : aeval (ρ.kernelDifferential F x) p = 0) :
    IsClosed (orbit (rationalPoints G) x) := by
  let D := ρ.kernelDifferential F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hD : Continuous D := IsModuleTopology.continuous_of_linearMap D
  have hroot (w : Space G) (hw : w ∈ orbit (rationalPoints G) x) : aeval (D w) p = 0 := by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hw
    exact aeval_smul_eq_zero ρ x p hx g
  apply isClosed_of_closure_subset
  intro y hy
  have hy' : aeval (D y) p = 0 :=
    closure_minimal (fun w hw => hroot w hw)
      (isClosed_eq (p.continuous_aeval.comp hD) continuous_const) hy
  obtain ⟨hneigh, hrigid⟩ := SeparableSlice.rigidity (D y) hp hy'
  have hbr (z : Space G) : D ⁅y, z⁆ = D y * D z - D z * D y := ρ.kernelDifferential_commutator F y z
  have hc (z : Space G) (h : ⁅y, z⁆ = 0) : Commute (D y) (D z) :=
    sub_eq_zero.mp (by rw [← hbr, h, map_zero])
  have hd : Disjoint (commutingVectors y) (LinearMap.range (LieAlgebra.ad F (Space G) y)) := by
    rw [Submodule.disjoint_def]
    rintro _ h ⟨z, rfl⟩
    have h' := hc ⁅y, z⁆ (LinearMap.mem_ker.mp h)
    rw [hbr] at h'
    apply hi
    change D ⁅y, z⁆ = D 0
    rw [hbr, (hrigid (D z) h').eq, sub_self, map_zero]
  obtain ⟨W, hW, ho, hm⟩ := mem_nhds_iff.mp (hD.continuousAt.eventually hneigh)
  obtain ⟨U, hU, hmem, hlift⟩ := open_commutingVectors y hd W ho hm
  obtain ⟨v, hv, hvx⟩ := mem_closure_iff.mp hy U hU hmem
  obtain ⟨g, z, hz, hcz, rfl⟩ := hlift v hv
  obtain ⟨k, hk⟩ := mem_orbit_iff.mp hvx
  have hz' : z ∈ orbit (rationalPoints G) x :=
    mem_orbit_iff.mpr ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩
  have heq : D y = D z := hW hz ⟨hc z hcz, hroot z hz'⟩
  rwa [hi heq]

theorem closed_orbit_semisimple [CompleteSpace F] [Smooth G.X.hom]
    (x : Space G) (hx : Lie.IsSemisimpleElement G x.toMul) :
    IsClosed (orbit (rationalPoints G) x) := by
  obtain ⟨n, ρ, hi⟩ := Lie.exists_injective_kernelDifferential (G := G)
  exact closed_orbit_of_separable ρ hi x (SeparableSlice.separable_minpoly (hx n ρ))
    (minpoly.aeval _ _)

end Complete

theorem closed_orbit_semisimple_local {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
    (x : Space G) (hx : Lie.IsSemisimpleElement G x.toMul) :
    IsClosed (orbit (rationalPoints G) x) := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : CompleteSpace F := LocalGalois.localNormedField_complete F
  exact closed_orbit_semisimple x hx

end Langlands.Endoscopy.Weighted.RationalLie
