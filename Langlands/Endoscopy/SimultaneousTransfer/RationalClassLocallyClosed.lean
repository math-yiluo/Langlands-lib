import Langlands.Endoscopy.SimultaneousTransfer.RationalClassOpen

/-! # Local closedness of rational twisted orbits -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

universe u

/-- Local closedness in the rational point topology, including at nonsemisimple points. -/
def RationalClassLocallyClosedStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G → ∀ (θ : G ≅ G) (p : rationalPoints G),
    IsLocallyClosed (Set.range fun x => (rationalTwist θ).conj x p)

/-- Use the zero locus of the orbit-map kernel and all its translates to
obtain an invariant closed set on which the orbit is relatively open. -/
theorem rationalClassLocallyClosed : RationalClassLocallyClosedStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ hG θ p
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsIntegral G.X.left := CharacterLatticeProof.isIntegral_of_smooth F G.X.hom
  let : IsDomain (AffineCoordinateRing F G.X) := inferInstanceAs (IsDomain Γ(G.X.left, ⊤))
  have : Algebra.FiniteType F (AffineCoordinateRing F G.X) :=
    (affineCoordinate_finiteType_iff F G.X).mpr inferInstance
  let φ := affineCoordinatePullback F (twistedOrbitMap θ p)
  obtain ⟨f, hf0, V, hV, hVeq⟩ := exists_isOpen_inter_eq_image F φ
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero hG f hf0
  let e := affineRationalPointHomeomorph F G.X
  let B := rationalTwist θ
  let Z := {z : AlgPoint F (AffineCoordinateRing F G.X) F | ∀ a, φ a = 0 → z a = 0}
  have hZ : IsClosed Z := by
    have heq : Z = ⋂ a : {a // φ a = 0}, {z | z a.val = 0} := by
      ext z
      exact ⟨fun h => Set.mem_iInter.mpr fun a => h _ a.property,
        fun h a ha => Set.mem_iInter.mp h ⟨a,ha⟩⟩
    rw [heq]
    exact isClosed_iInter fun a => isClosed_eq (AlgPoint.continuous_eval a.val) continuous_const
  let Y : Set (rationalPoints G) := ⋂ x, B.conj x ⁻¹' (e ⁻¹' Z)
  have hY : IsClosed Y := by
    refine isClosed_iInter fun x => (hZ.preimage e.continuous).preimage ?_
    change Continuous fun y : rationalPoints G => x⁻¹ * y * rationalPoints.mapEquiv θ x
    exact (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨⋃ x, B.conj x ⁻¹' (e ⁻¹' V), Y,
    isOpen_iUnion_conj_preimage θ _ (hV.preimage e.continuous), hY, Eq.symm ?_⟩
  refine iUnion_preimage_inter_eq_range B p Y _ ?_ ?_ ?_ x₀ ?_
  · intro x y hy
    refine Set.mem_iInter.mpr fun t => ?_
    change e (B.conj t (B.conj x y)) ∈ Z
    rw [← B.conj_mul]
    exact Set.mem_iInter.mp hy (x * t)
  · refine Set.mem_iInter.mpr fun x => ?_
    change e ((rationalTwist θ).conj x p) ∈ Z
    rw [affineRationalPointHomeomorph_conj]
    intro a ha
    change e x (φ a) = 0
    rw [ha]
    exact map_zero (e x).toAlgHom
  · intro y hyV hyY
    have hy : e y ∈ Z := by
      have h : e (B.conj 1 y) ∈ Z := Set.mem_iInter.mp hyY 1
      rwa [twistedSpace_conj_one] at h
    have hm : e y ∈ V ∩ Z := ⟨hyV,hy⟩
    change V ∩ Z = _ at hVeq
    rw [hVeq] at hm
    obtain ⟨w, -, hw⟩ := hm
    refine ⟨e.symm w, e.injective ?_⟩
    rw [affineRationalPointHomeomorph_conj, Homeomorph.apply_symm_apply]
    exact hw
  · change e ((rationalTwist θ).conj x₀ p) ∈ V
    rw [affineRationalPointHomeomorph_conj]
    have h : AlgPoint.precomp φ (e x₀) ∈ V ∩ Z := by
      change V ∩ Z = _ at hVeq
      rw [hVeq]
      exact ⟨e x₀, hx₀, rfl⟩
    exact h.1

end Langlands.Endoscopy.SimultaneousTransfer
