import Langlands.Endoscopy.Weighted.DiagramJordan
import Langlands.Endoscopy.Weighted.TwistedJordanProof
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.GroupScheme.GeneralLinearPointTopology
import Mathlib.Analysis.Matrix.Normed
import Langlands.Endoscopy.Weighted.Exponential.UnipotentOpen

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology ValuativeRel
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField LocalGalois.Separable LocalGalois

namespace JordanAux

variable {p : ℕ}

open private Langlands.Endoscopy.Weighted.ToralDensity.PowLimit Langlands.Endoscopy.Weighted.ToralDensity.eventual_pow from
  Langlands.Endoscopy.Weighted.Exponential.UnipotentOpen

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

private theorem ordinary (G : Type*) [Group G] [TopologicalSpace G] :
    TwistedRealization (TwistedSpace.ofAut (MulEquiv.refl G)) (MonoidHom.id G) id :=
  ⟨IsClosedEmbedding.id, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem openSubgroup [IsMulCommutative G] [CompactSpace G]
    {A : Type*} [NormedRing A] (hp : ‖(p : A)‖ < 1)
    (ρ : G →* A) (hρ : Continuous ρ) (hi : Function.Injective ρ) :
    ∃ U : OpenSubgroup G, ∀ y ∈ U, IsTopUnipotent p y := by
  let U : Subgroup G := {
    carrier := {x | IsTopUnipotent p x}
    one_mem' := by simp [IsTopUnipotent]
    mul_mem' := by
      intro x y hx hy
      change IsTopUnipotent p x at hx
      change IsTopUnipotent p y at hy
      change IsTopUnipotent p (x * y)
      unfold IsTopUnipotent at *
      have hc : Commute x y := isMulCommutative_iff.mp (inferInstance : IsMulCommutative G) x y
      simpa only [hc.mul_pow, one_mul] using hx.mul hy
    inv_mem' := by
      intro x hx
      change IsTopUnipotent p x at hx
      change IsTopUnipotent p x⁻¹
      unfold IsTopUnipotent at *
      simpa only [inv_pow, inv_one] using hx.inv }
  refine ⟨⟨U, U.isOpen_of_mem_nhds (g := 1) ?_⟩, fun _ h => h⟩
  have h : Tendsto ρ (𝓝 1) (𝓝 1) := by simpa only [map_one] using hρ.tendsto 1
  filter_upwards [h.eventually (Langlands.Endoscopy.Weighted.ToralDensity.eventual_pow hp)] with x hx
  change IsTopUnipotent p x
  apply (hρ.isClosedEmbedding hi).isEmbedding.tendsto_nhds_iff.mpr
  simpa only [Function.comp_def, map_pow, map_one, Langlands.Endoscopy.Weighted.ToralDensity.PowLimit] using hx

private theorem existsJordan (hp : p.Prime) {A : Type*} [NormedRing A] (ha : ‖(p : A)‖ < 1)
    (ρ : G →* A) (hρ : Continuous ρ) (hi : Function.Injective ρ)
    (x : G) (hx : IsCompactElement x) :
    ∃ e u, IsTwistedJordan p (TwistedSpace.ofAut (MulEquiv.refl G)) id x e u := by
  let K := (Subgroup.zpowers x).topologicalClosure
  let : CompactSpace K := isCompact_iff_compactSpace.mp (show IsCompact (K : Set G) from hx)
  let x' : K := ⟨x, subset_closure (Subgroup.mem_zpowers x)⟩
  have hU := openSubgroup ha (ρ.comp K.subtype) (hρ.comp continuous_subtype_val)
    (hi.comp Subtype.val_injective)
  obtain ⟨e, u, h⟩ := (twistedJordan p hp _ _ _ (ordinary K)).1 hU x'
    (isClosed_closure.isCompact) ⟨1, Nat.one_pos, by simp, _, rfl⟩
  refine ⟨e.val, u.val, congrArg K.subtype h.factor, congrArg K.subtype h.commute, ?_, ?_⟩
  · obtain ⟨n, hn, hpn, he⟩ := h.finite
    refine ⟨n, hn, hpn, ?_⟩
    exact (map_pow K.subtype e n).symm.trans ((congrArg K.subtype he).trans (map_one _))
  · have ht := (continuous_subtype_val.tendsto (1 : K)).comp h.unipotent
    simpa only [Function.comp_def, Subgroup.coe_pow, Subgroup.coe_one, IsTopUnipotent] using ht

private theorem fixed (hp : p.Prime) {x e u : G}
    (h : IsTwistedJordan p (TwistedSpace.ofAut (MulEquiv.refl G)) id x e u)
    (f : G →* G) (hf : Continuous f) {z : G} (hc : z ∈ Subgroup.center G)
    (hz : DiagramTorsion p z) (hx : f x = z * x) : f u = u := by
  let K := f.eqLocus (MonoidHom.id G)
  have hK : IsClosed (K : Set G) := isClosed_eq hf continuous_id
  apply ((twistedJordan p hp _ _ _ (ordinary G)).2 _ _ _ h).2.2.2 K hK |>.mpr
  obtain ⟨n, hn, hpn, hzn⟩ := hz
  refine ⟨n, hn, hpn, x ^ n, ?_, rfl⟩
  change f (x ^ n) = x ^ n
  have hzx : Commute z x := (Subgroup.mem_center_iff.mp hc x).symm
  rw [map_pow, hx, hzx.mul_pow, hzn, one_mul]

local instance coeffTopology {F E : Type} [Field F] [NontriviallyNormedField E] [Algebra F E]
    (H : GroupScheme (Spec (CommRingCat.of F))) :
    TopologicalSpace (H.affinePoints (CommAlgCat.of F E)) :=
  H.affinePointsTopologicalSpace (CommAlgCat.of F E)

private theorem existsAffine {F E : Type} [Field F] [NontriviallyNormedField E]
    [Algebra F E] (H : GroupScheme (Spec (CommRingCat.of F)))
    (hH : IsConnectedReductive H) (hp : p.Prime) (hn : ‖(p : E)‖ < 1)
    (x : H.affinePoints (CommAlgCat.of F E)) (hx : IsCompactElement x) :
    ∃ e u, IsTwistedJordan p (TwistedSpace.ofAut (MulEquiv.refl _)) id x e u := by
  have : Smooth H.X.hom := hH.smooth
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement F H hH.isAffineHom inferInstance
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  let S := CommAlgCat.of F E
  have : IsTopologicalGroup (H.affinePoints S) := H.affinePointsIsTopologicalGroup S
  have : T2Space (H.affinePoints S) := H.affinePointsT2Space S
  let L := GeneralLinear.affinePointsHomeomorph (Fin n) (CommRingCat.of F) S
  let r := (Units.coeHom (Matrix (Fin n) (Fin n) E)).comp
    (L.toMulEquiv.toMonoidHom.comp (H.affinePointsTarget ρ S))
  have hr := isEmbedding_affinePointsTarget H _ S ρ
  have hpn : ‖(p : Matrix (Fin n) (Fin n) E)‖ < 1 := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => rw [Subsingleton.elim (p : Matrix (Fin n) (Fin n) E) 0, norm_zero]; exact zero_lt_one
    | inr h =>
      rw [← map_natCast (algebraMap E (Matrix (Fin n) (Fin n) E)), norm_algebraMap']
      exact hn
  exact existsJordan hp hpn r (Units.continuous_val.comp (L.continuous.comp hr.continuous))
    (Units.val_injective.comp (L.injective.comp hr.injective)) x hx

end JordanAux

open JordanAux

set_option maxHeartbeats 1000000 in
theorem diagramJordan : DiagramJordanStatement := by
  intro F _ _ _ _ _ D Z
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := sepClosureNormedField F
  let := spectralNorm.normedAlgebra F (SeparableClosure F)
  intro A
  let G := D.H.affinePoints A
  let : TopologicalSpace G := D.H.affinePointsTopologicalSpace A
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  have : IsTopologicalGroup G := D.H.affinePointsIsTopologicalGroup A
  have : T2Space G := D.H.affinePointsT2Space A
  have hp := residueChar_prime F
  intro gamma hr hc hC
  constructor
  · have hn : ‖(residueChar F : SeparableClosure F)‖ < 1 := by
      have ht := (LocalField.valuation_lt_one_iff_tendsto_pow _).mp (valuation_residueChar_lt_one F)
      exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp (by
        simpa only [Function.comp_def, map_pow, map_natCast, map_zero] using
          ((continuous_algebraMap F (SeparableClosure F)).tendsto 0).comp ht)
    obtain ⟨e, u, h⟩ := existsAffine D.H D.redH hp hn gamma hc
    refine ⟨u, e, h.factor, Eq.symm h.commute, hc, hC, ?_, h.unipotent, h.finite⟩
    intro σ
    have his : Isometry σ := by
      apply Isometry.of_dist_eq
      intro x y
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (spectralNorm_eq_of_equiv σ _).symm
    let f := D.H.affinePointMap (CommAlgCat.ofHom σ.toAlgHom)
    have hf : Continuous f := D.H.continuous_affinePointMap (CommAlgCat.ofHom σ.toAlgHom) his.continuous
    apply fixed hp h f hf (Z.centerH σ) _ (hr σ)
    obtain ⟨n, hn', hpn, hz⟩ := Z.tame σ
    exact ⟨n, hn', hpn, by rw [← map_pow, ← map_pow, hz, map_one, map_one]⟩
  · intro Q Q'
    have hu := (twistedJordan _ hp _ _ _ (ordinary G)).2 gamma Q.ε Q.unipotent
      ⟨Q.product, Q.commute.eq.symm, Q.torsion, Q.top⟩
    exact (hu.1 Q'.ε Q'.unipotent ⟨Q'.product, Q'.commute.eq.symm, Q'.torsion, Q'.top⟩).symm

end Langlands.Endoscopy.Weighted.Unramified
